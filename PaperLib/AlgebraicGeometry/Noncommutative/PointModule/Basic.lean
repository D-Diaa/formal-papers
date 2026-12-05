module

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalProperties.Invertible
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RepresentationTheory.Quiver.ModuleDecomposition
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.BaseChange

/-!
# Point Modules of Non-Connected Graded Algebras and Auxiliary Quiver Representations

Locally free rank-1 modules over commutative rings, weak, strong, and classical truncated point
modules for quiver algebras `A = kQ / I`, the truncated dual module `PointDual` over `Qᵒᵖ`, the
equivalence between width `d + 1` graded `RQ`-modules annihilating `I` and `RQ^{(d)}`-modules
annihilating `I^{(d)}`, and weighted and unweighted auxiliary quivers `Q_M^{wt}` and `Q_M`.

## Main declarations

* `TauCeti.PathAlgebra.IsLocallyFreeRankOne`,
  `TauCeti.PathAlgebra.isLocallyFreeRankOne_iff_invertible`,
  `TauCeti.PathAlgebra.isLocallyFreeRankOne_self`,
  `TauCeti.PathAlgebra.isLocallyFreeRankOne_dual`,
  `TauCeti.PathAlgebra.isLocallyFreeRankOne_baseChange`,
  `TauCeti.PathAlgebra.isLocallyFreeRankOne_iff_finrank_eq_one`: Zariski-locally free rank-1
  modules and equivalence with `Module.Invertible`.
* `TauCeti.PathAlgebra.baseChangeHom`, `TauCeti.PathAlgebra.baseChangeIdeal`,
  `TauCeti.PathAlgebra.QuotientAlg`, `TauCeti.PathAlgebra.quotientAlgMk`,
  `TauCeti.PathAlgebra.AnnihilatesIdeal`, `TauCeti.PathAlgebra.quotientAlgActionHom`,
  `TauCeti.PathAlgebra.opIdeal`: base change `kQ →ₐ[k] RQ`, quotient algebra `RQ ⧸ I_R`, and
  opposite ideals.
* `TauCeti.PathAlgebra.vertexPiece`, `TauCeti.PathAlgebra.IsGeneratedInDegreeZero`,
  `TauCeti.PathAlgebra.IsTruncatedClassicalPointModule`,
  `TauCeti.PathAlgebra.IsTruncatedWeakPointModule`, `TauCeti.PathAlgebra.PointDual`,
  `TauCeti.PathAlgebra.pointDualPiece`, `TauCeti.PathAlgebra.pointDualVertexPieceEquiv`,
  `TauCeti.PathAlgebra.IsTruncatedStrongPointModule`,
  `TauCeti.PathAlgebra.isTruncatedStrongPointModule_iff_weak_and_dual_gen`: vertex-graded pieces,
  classical, weak, and strong truncated point modules, and truncated duality.
* `TauCeti.PathAlgebra.forgetAuxPath`, `TauCeti.PathAlgebra.auxActionAlgHom`,
  `TauCeti.PathAlgebra.auxModule`, `TauCeti.PathAlgebra.isGradedHom_iff_auxLinear`,
  `TauCeti.PathAlgebra.auxActionAlgHom_shiftEndoPow_unwrapElement`,
  `TauCeti.PathAlgebra.annihilates_unwrapIdeal`: `RQ^{(d)}`-module structure and relation
  unwrapping.
* `TauCeti.PathAlgebra.VertexTriv`, `TauCeti.PathAlgebra.gaugeUnit`,
  `TauCeti.PathAlgebra.auxWeight`, `TauCeti.PathAlgebra.auxWeight_gauge`,
  `TauCeti.PathAlgebra.ModuleAuxQuiver`, `TauCeti.PathAlgebra.moduleAuxQuiverChangeTriv`,
  `TauCeti.PathAlgebra.dualTriv`, `TauCeti.PathAlgebra.auxWeight_pointDual`,
  `TauCeti.PathAlgebra.moduleAuxQuiverDualVertexEquiv`,
  `TauCeti.PathAlgebra.moduleAuxQuiverDualArrowEquiv`: arrow weights, gauge rescaling, support
  auxiliary quivers, and duality `Q_{M^∨} ≅ Q_Mᵒᵖ`.
-/

public section

universe u v w z

namespace TauCeti.PathAlgebra

open _root_.Quiver
open scoped TensorProduct

/-! ### 1. Locally free rank-1 modules over commutative rings -/

section LocallyFreeRankOne

variable (R : Type w) (M : Type z) [CommRing R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is Zariski-locally free of rank 1 if a finite partition of unity
`s : Finset R` (`Ideal.span s = ⊤`) trivializes `M` over every `Localization.Away f`. -/
def IsLocallyFreeRankOne : Prop :=
  ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
    ∀ f ∈ s, Nonempty (LocalizedModule (Submonoid.powers f) M ≃ₗ[Localization.Away f]
      Localization.Away f)

theorem isLocallyFreeRankOne_def :
    IsLocallyFreeRankOne R M = ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f ∈ s, Nonempty (LocalizedModule (Submonoid.powers f) M ≃ₗ[Localization.Away f]
        Localization.Away f) := (rfl)

@[simp, grind =] theorem isLocallyFreeRankOne_iff :
    IsLocallyFreeRankOne R M ↔ ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f ∈ s, Nonempty (LocalizedModule (Submonoid.powers f) M ≃ₗ[Localization.Away f]
        Localization.Away f) := Iff.rfl

/-- `IsLocallyFreeRankOne R M` is equivalent to Mathlib's `Module.Invertible R M`. -/
theorem isLocallyFreeRankOne_iff_invertible : IsLocallyFreeRankOne R M ↔ Module.Invertible R M := by
  constructor
  · rintro ⟨s, hs, htriv⟩
    have : Module.Finite R M := Module.Finite.of_localizationSpan_finite s hs fun g ↦
      let ⟨e⟩ := htriv g.1 g.2; Module.Finite.equiv e.symm
    refine Module.Invertible.of_localized_maximal fun m hm ↦ ?_
    obtain ⟨f, hf, hfm⟩ := Set.not_subset.mp fun hsub ↦
      hm.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr hsub))
    obtain ⟨e⟩ := htriv f hf
    let _ : Algebra (Localization.Away f) (Localization.AtPrime m) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away f)
        (Localization.AtPrime m) (Submonoid.powers f) m.primeCompl
        (by rintro _ ⟨n, rfl⟩; exact m.primeCompl.pow_mem hfm n)
    have : IsScalarTower R (Localization.Away f) (Localization.AtPrime m) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by simp [RingHom.algebraMap_toAlgebra]
    have : Module.Invertible (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) :=
      Module.Invertible.congr e.symm
    exact Module.Invertible.congr ((LocalizedModule.equivTensorProduct m.primeCompl M).trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.Away f)
        (Localization.AtPrime m) (Localization.AtPrime m) M).symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Localization.AtPrime m) _)
          (LocalizedModule.equivTensorProduct (Submonoid.powers f) M).symm))).symm
  · intro _
    obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization (R := R) (M := M)
    exact ⟨s, hs, fun f hf ↦ Module.Invertible.free_iff_linearEquiv.mp (hfree f hf)⟩

/-- The base ring `R` is locally free of rank 1 over itself. -/
theorem isLocallyFreeRankOne_self : IsLocallyFreeRankOne R R :=
  (isLocallyFreeRankOne_iff_invertible R R).mpr inferInstance

variable {R M}

/-- `IsLocallyFreeRankOne` transfers along `R`-linear equivalences. -/
theorem IsLocallyFreeRankOne.congr {N : Type*} [AddCommGroup N] [Module R N]
    (h : IsLocallyFreeRankOne R M) (e : M ≃ₗ[R] N) : IsLocallyFreeRankOne R N :=
  (isLocallyFreeRankOne_iff_invertible R N).mpr <|
    let _ := (isLocallyFreeRankOne_iff_invertible R M).mp h; Module.Invertible.congr e

/-- `IsLocallyFreeRankOne` is invariant under `R`-linear equivalence. -/
theorem isLocallyFreeRankOne_congr {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsLocallyFreeRankOne R M ↔ IsLocallyFreeRankOne R N :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Every globally free rank-1 module `M ≃ₗ[R] R` is locally free of rank 1. -/
theorem isLocallyFreeRankOne_of_equiv_self (e : M ≃ₗ[R] R) : IsLocallyFreeRankOne R M :=
  (isLocallyFreeRankOne_self R).congr e.symm

/-- The `R`-dual `Module.Dual R M` of a locally free rank-1 module is locally free of rank 1. -/
theorem isLocallyFreeRankOne_dual (h : IsLocallyFreeRankOne R M) :
    IsLocallyFreeRankOne R (Module.Dual R M) := by
  rw [isLocallyFreeRankOne_iff_invertible] at h ⊢; infer_instance

/-- Base change `R' ⊗[R] M` preserves `IsLocallyFreeRankOne`. -/
theorem isLocallyFreeRankOne_baseChange (R' : Type*) [CommRing R'] [Algebra R R']
    (h : IsLocallyFreeRankOne R M) : IsLocallyFreeRankOne R' (R' ⊗[R] M) := by
  rw [isLocallyFreeRankOne_iff_invertible] at h ⊢; infer_instance

/-- Over a field `K`, a vector space `V` is locally free of rank 1 iff `Module.finrank K V = 1`. -/
theorem isLocallyFreeRankOne_iff_finrank_eq_one {K : Type w} {V : Type z}
    [Field K] [AddCommGroup V] [Module K V] :
    IsLocallyFreeRankOne K V ↔ Module.finrank K V = 1 := by
  rw [isLocallyFreeRankOne_iff_invertible]
  refine ⟨fun _ ↦ Module.Invertible.finrank_eq_one K V, fun h ↦ ?_⟩
  obtain ⟨v, hv0, hv⟩ := (finrank_eq_one_iff' (K := K) (V := V)).mp h
  exact Module.Invertible.congr <| LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V v)
    ⟨fun a b hab ↦ sub_eq_zero.mp ((smul_eq_zero.mp
      (by simpa [sub_smul] using sub_eq_zero.mpr hab)).resolve_right hv0), hv⟩

end LocallyFreeRankOne

/-! ### 2. Base change, weak/classical point modules, dual modules, and strong point modules -/

section BaseChangeAndQuotient

variable {k : Type*} {Q : Type u} [CommRing k] [Quiver.{v} Q] [Finite Q]

/-- Base-change ring homomorphism `kQ →+* RQ` fixing basis paths and applying `algebraMap k R`. -/
noncomputable def baseChangeHom (R : Type w) [CommRing R] [Algebra k R] :
    pathAlgebra k Q →+* pathAlgebra R Q :=
  let _ : Algebra k (pathAlgebra R Q) := Algebra.compHom (pathAlgebra R Q) (algebraMap k R)
  (RingHom.pathAlgebraBaseChangeAlgHom (algebraMap k R)
    (AlgHom.id R (pathAlgebra R Q))).toRingHom

variable {R : Type w} [CommRing R] [Algebra k R]

@[simp, grind =] theorem baseChangeHom_ofPath (x : TauCeti.Quiver.TotalPath Q) :
    baseChangeHom (k := k) (Q := Q) R (ofPath x) = ofPath x := by
  let _ : Algebra k (pathAlgebra R Q) := Algebra.compHom (pathAlgebra R Q) (algebraMap k R)
  exact RingHom.pathAlgebraBaseChangeAlgHom_ofPath (algebraMap k R)
    (AlgHom.id R (pathAlgebra R Q)) x

@[simp, grind =] theorem baseChangeHom_single (x : TauCeti.Quiver.TotalPath Q) (c : k) :
    baseChangeHom (k := k) (Q := Q) R (single x c) = single x (algebraMap k R c) := by
  rw [single_eq_smul_ofPath, baseChangeHom]
  let _ : Algebra k (pathAlgebra R Q) := Algebra.compHom (pathAlgebra R Q) (algebraMap k R)
  change (RingHom.pathAlgebraBaseChangeAlgHom (algebraMap k R)
      (AlgHom.id R (pathAlgebra R Q))) (c • ofPath x) = single x (algebraMap k R c)
  rw [map_smul, RingHom.pathAlgebraBaseChangeAlgHom_ofPath, AlgHom.id_apply, Algebra.smul_def,
    Algebra.compHom_algebraMap_eq, RingHom.comp_apply, ← Algebra.smul_def, single_eq_smul_ofPath]

/-- The base-changed two-sided ideal `I_R ⊆ RQ` generated by the image of `I ⊆ kQ`. -/
noncomputable def baseChangeIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) :
    TwoSidedIdeal (pathAlgebra R Q) := I.map (baseChangeHom (k := k) (Q := Q) R)

theorem baseChangeIdeal_def (I : TwoSidedIdeal (pathAlgebra k Q)) :
    baseChangeIdeal (R := R) I = I.map (baseChangeHom (k := k) (Q := Q) R) := (rfl)

/-- The quotient `R`-algebra `A_R = RQ / I_R`. -/
noncomputable abbrev QuotientAlg (I : TwoSidedIdeal (pathAlgebra k Q)) : Type _ :=
  pathAlgebra R Q ⧸ (baseChangeIdeal (R := R) I).asIdeal

/-- Canonical quotient `R`-algebra homomorphism `RQ →ₐ[R] RQ / I_R`. -/
noncomputable def quotientAlgMk (I : TwoSidedIdeal (pathAlgebra k Q)) :
    pathAlgebra R Q →ₐ[R] QuotientAlg (R := R) I :=
  Ideal.Quotient.mkₐ R (baseChangeIdeal (R := R) I).asIdeal

/-- A `pathAlgebra R Q`-module `M` annihilates `I` if `baseChangeIdeal R I` acts as zero. -/
def AnnihilatesIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) (M : Type z) [AddCommGroup M]
    [Module (pathAlgebra R Q) M] : Prop :=
  ∀ a ∈ baseChangeIdeal (R := R) I, ∀ m : M, a • m = 0

theorem annihilatesIdeal_def (I : TwoSidedIdeal (pathAlgebra k Q)) (M : Type z) [AddCommGroup M]
    [Module (pathAlgebra R Q) M] :
    AnnihilatesIdeal (R := R) I M = ∀ a ∈ baseChangeIdeal (R := R) I, ∀ m : M, a • m = 0 := (rfl)

@[simp, grind =] theorem annihilatesIdeal_iff (I : TwoSidedIdeal (pathAlgebra k Q)) (M : Type z)
    [AddCommGroup M] [Module (pathAlgebra R Q) M] :
    AnnihilatesIdeal (R := R) I M ↔ ∀ a ∈ baseChangeIdeal (R := R) I, ∀ m : M, a • m = 0 := Iff.rfl

/-- An `RQ`-module `M` annihilating `I` descends canonically to a `QuotientAlg R I`-module. -/
noncomputable def quotientAlgActionHom {I : TwoSidedIdeal (pathAlgebra k Q)}
    {M : Type z} [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M]
    [IsScalarTower R (pathAlgebra R Q) M] (hI : AnnihilatesIdeal (R := R) I M) :
    QuotientAlg (R := R) I →ₐ[R] Module.End R M :=
  Ideal.Quotient.liftₐ (baseChangeIdeal (R := R) I).asIdeal (Algebra.lsmul R R M) fun a ha ↦
    LinearMap.ext fun m ↦ hI a (TwoSidedIdeal.mem_asIdeal.mp ha) m

@[simp, grind =] theorem quotientAlgActionHom_mk {I : TwoSidedIdeal (pathAlgebra k Q)}
    {M : Type z} [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M]
    [IsScalarTower R (pathAlgebra R Q) M] (hI : AnnihilatesIdeal (R := R) I M)
    (a : pathAlgebra R Q) (m : M) :
    quotientAlgActionHom hI (quotientAlgMk (R := R) I a) m = a • m := by
  change (Ideal.Quotient.liftₐ (baseChangeIdeal (R := R) I).asIdeal (Algebra.lsmul R R M) _
    (Ideal.Quotient.mk (baseChangeIdeal (R := R) I).asIdeal a)) m = a • m
  rw [Ideal.Quotient.liftₐ_apply]; rfl

/-- The opposite two-sided ideal `Iᵒᵖ ⊆ kQᵒᵖ` pulled back along `opAlgEquiv`. -/
noncomputable def opIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) :
    TwoSidedIdeal (pathAlgebra k Qᵒᵖ) := I.op.comap (opAlgEquiv k Q)

theorem opIdeal_def (I : TwoSidedIdeal (pathAlgebra k Q)) :
    opIdeal I = I.op.comap (opAlgEquiv k Q) := (rfl)

@[simp, grind =] theorem mem_opIdeal_iff {I : TwoSidedIdeal (pathAlgebra k Q)}
    {x : pathAlgebra k Qᵒᵖ} : x ∈ opIdeal I ↔ (opAlgEquiv k Q x).unop ∈ I := by
  rw [opIdeal_def, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_op_iff]

end BaseChangeAndQuotient

section GradedPointModules

variable {k : Type*} {R : Type w} {Q : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [Quiver.{v} Q] [Finite Q] {M : Type z} [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M]

/-- A graded `pathAlgebra R Q`-module `(M, ℳ)` is generated in degree `0` if every `ℳ (i + 1)` is
spanned over `R` by `{a • m | a : s ⟶ t, m ∈ ℳ i}`. -/
def IsGeneratedInDegreeZero (ℳ : ℕ → Submodule R M) : Prop :=
  ∀ i : ℕ, ℳ (i + 1) ≤ Submodule.span R {y : M | ∃ (s t : Q) (a : s ⟶ t) (m : M),
    m ∈ ℳ i ∧ y = (ofArrow a : pathAlgebra R Q) • m}

theorem isGeneratedInDegreeZero_def (ℳ : ℕ → Submodule R M) :
    IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ = ∀ i : ℕ, ℳ (i + 1) ≤
      Submodule.span R {y : M | ∃ (s t : Q) (a : s ⟶ t) (m : M),
        m ∈ ℳ i ∧ y = (ofArrow a : pathAlgebra R Q) • m} := (rfl)

@[simp, grind =] theorem isGeneratedInDegreeZero_iff (ℳ : ℕ → Submodule R M) :
    IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ↔ ∀ i : ℕ, ℳ (i + 1) ≤
      Submodule.span R {y : M | ∃ (s t : Q) (a : s ⟶ t) (m : M),
        m ∈ ℳ i ∧ y = (ofArrow a : pathAlgebra R Q) • m} := Iff.rfl

/-- An `ℕ`-graded `pathAlgebra R Q`-module `(M, ℳ)` is a **truncated classical `R`-point module**
of width `d + 1` if it annihilates `I`, is generated in degree `0`, satisfies `M_0 ≃ₗ[R] R`, every
`M_i` (`i ≤ d`) is locally free of rank `1`, and `M_i = ⊥` for `i > d`. -/
def IsTruncatedClassicalPointModule (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) : Prop :=
  AnnihilatesIdeal (R := R) I M ∧ IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧
    Nonempty (ℳ 0 ≃ₗ[R] R) ∧ (∀ i ≤ d, IsLocallyFreeRankOne R (ℳ i)) ∧ (∀ i, d < i → ℳ i = ⊥)

theorem isTruncatedClassicalPointModule_def (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) :
    IsTruncatedClassicalPointModule (R := R) I d ℳ = (AnnihilatesIdeal (R := R) I M ∧
      IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧ Nonempty (ℳ 0 ≃ₗ[R] R) ∧
      (∀ i ≤ d, IsLocallyFreeRankOne R (ℳ i)) ∧ (∀ i, d < i → ℳ i = ⊥)) := (rfl)

@[simp, grind =] theorem isTruncatedClassicalPointModule_iff
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (ℳ : ℕ → Submodule R M) :
    IsTruncatedClassicalPointModule (R := R) I d ℳ ↔ AnnihilatesIdeal (R := R) I M ∧
      IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧ Nonempty (ℳ 0 ≃ₗ[R] R) ∧
      (∀ i ≤ d, IsLocallyFreeRankOne R (ℳ i)) ∧ (∀ i, d < i → ℳ i = ⊥) := Iff.rfl

variable [IsScalarTower R (pathAlgebra R Q) M]

/-- The `(i, j)` vertex piece `e_j M_i` of an `ℕ`-graded `pathAlgebra R Q`-module `(M, ℳ)`. -/
noncomputable def vertexPiece (ℳ : ℕ → Submodule R M) (i : ℕ) (j : Q) : Submodule R M :=
  vertexComponent R M j ⊓ ℳ i

theorem vertexPiece_def (ℳ : ℕ → Submodule R M) (i : ℕ) (j : Q) :
    vertexPiece (R := R) (Q := Q) ℳ i j = vertexComponent R M j ⊓ ℳ i := (rfl)

@[simp, grind =] theorem mem_vertexPiece_iff {ℳ : ℕ → Submodule R M} {i : ℕ} {j : Q} {m : M} :
    m ∈ vertexPiece (R := R) (Q := Q) ℳ i j ↔
      (vertexIdempotent R j : pathAlgebra R Q) • m = m ∧ m ∈ ℳ i := by
  rw [vertexPiece_def, Submodule.mem_inf, mem_vertexComponent_iff_smul_eq_self]

/-- An `ℕ`-graded `pathAlgebra R Q`-module `(M, ℳ)` is a **truncated weak `R`-point module** of
width `d + 1` for `(Q, I)` if it annihilates `I`, is generated in degree `0`, vanishes in degrees
`> d`, and every vertex piece `e_j M_i` (`i ≤ d`) is Zariski-locally free of rank `1` over `R`. -/
def IsTruncatedWeakPointModule (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) : Prop :=
  AnnihilatesIdeal (R := R) I M ∧ IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧
    (∀ i ≤ d, ∀ j : Q, IsLocallyFreeRankOne R (vertexPiece (R := R) (Q := Q) ℳ i j)) ∧
    (∀ i, d < i → ℳ i = ⊥)

theorem isTruncatedWeakPointModule_def (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) :
    IsTruncatedWeakPointModule (R := R) I d ℳ = (AnnihilatesIdeal (R := R) I M ∧
      IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧
      (∀ i ≤ d, ∀ j : Q, IsLocallyFreeRankOne R (vertexPiece (R := R) (Q := Q) ℳ i j)) ∧
      (∀ i, d < i → ℳ i = ⊥)) := (rfl)

@[simp, grind =] theorem isTruncatedWeakPointModule_iff (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) (ℳ : ℕ → Submodule R M) :
    IsTruncatedWeakPointModule (R := R) I d ℳ ↔ AnnihilatesIdeal (R := R) I M ∧
      IsGeneratedInDegreeZero (R := R) (Q := Q) ℳ ∧
      (∀ i ≤ d, ∀ j : Q, IsLocallyFreeRankOne R (vertexPiece (R := R) (Q := Q) ℳ i j)) ∧
      (∀ i, d < i → ℳ i = ⊥) := Iff.rfl

end GradedPointModules

section PointDualCarrier

/-- Type synonym for `Module.Dual R M` with left `pathAlgebra R Qᵒᵖ`-action
`x • φ = φ ∘ ℓ_{(opAlgEquiv R Q x).unop}`. -/
@[expose] def PointDual (R : Type w) (_Q : Type u) (M : Type z) [CommRing R]
    [AddCommGroup M] [Module R M] : Type _ := Module.Dual R M

variable {R : Type w} {Q : Type u} {M : Type z} [CommRing R]
  [AddCommGroup M] [Module R M]

instance instAddCommGroupPointDual : AddCommGroup (PointDual R Q M) :=
  inferInstanceAs (AddCommGroup (Module.Dual R M))

instance instModuleRPointDual : Module R (PointDual R Q M) :=
  inferInstanceAs (Module R (Module.Dual R M))

/-- Identify `PointDual R Q M` with `Module.Dual R M` as `R`-modules. -/
@[expose] def toPointDual : Module.Dual R M ≃ₗ[R] PointDual R Q M := LinearEquiv.refl R _

/-- Unwrap `PointDual R Q M` back to `Module.Dual R M`. -/
@[expose] def ofPointDual : PointDual R Q M ≃ₗ[R] Module.Dual R M := LinearEquiv.refl R _

@[simp, grind =] theorem ofPointDual_toPointDual (φ : Module.Dual R M) :
    ofPointDual (R := R) (Q := Q) (toPointDual (R := R) (Q := Q) φ) = φ := rfl

@[simp, grind =] theorem toPointDual_ofPointDual (φ : PointDual R Q M) :
    toPointDual (R := R) (Q := Q) (ofPointDual (R := R) (Q := Q) φ) = φ := rfl

/-- Reversed grading `(M^\vee)_i` on `PointDual R Q M` of width `d + 1`: functionals supported on
`ℳ (d - i)` when `i ≤ d`, and `⊥` when `i > d`. -/
def pointDualPiece (d : ℕ) (ℳ : ℕ → Submodule R M) (i : ℕ) : Submodule R (PointDual R Q M) where
  carrier := {φ | (i ≤ d → ∀ p, p ≠ d - i → ∀ m ∈ ℳ p, ofPointDual φ m = 0) ∧ (d < i → φ = 0)}
  add_mem' {φ ψ} hφ hψ :=
    ⟨fun hi p hp m hm ↦ by
      change ofPointDual φ m + ofPointDual ψ m = 0
      rw [hφ.1 hi p hp m hm, hψ.1 hi p hp m hm, add_zero],
     fun hgt ↦ by rw [hφ.2 hgt, hψ.2 hgt, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' r {φ} hφ :=
    ⟨fun hi p hp m hm ↦ by change r * ofPointDual φ m = 0; rw [hφ.1 hi p hp m hm, mul_zero],
     fun hgt ↦ by rw [hφ.2 hgt, smul_zero]⟩

@[simp, grind =] theorem mem_pointDualPiece_of_le {d i : ℕ} (hi : i ≤ d)
    {ℳ : ℕ → Submodule R M} {φ : PointDual R Q M} :
    φ ∈ pointDualPiece (R := R) (Q := Q) d ℳ i ↔
      ∀ p, p ≠ d - i → ∀ m ∈ ℳ p, ofPointDual φ m = 0 :=
  ⟨fun h ↦ h.1 hi, fun h ↦ ⟨fun _ ↦ h, fun hgt ↦ False.elim (by omega)⟩⟩

@[simp, grind =] theorem pointDualPiece_eq_bot_of_gt {d i : ℕ} (hi : d < i)
    (ℳ : ℕ → Submodule R M) : pointDualPiece (R := R) (Q := Q) d ℳ i = ⊥ := by
  ext φ; exact ⟨fun h ↦ h.2 hi, fun h ↦ ⟨fun hle ↦ False.elim (by omega), fun _ ↦ h⟩⟩

end PointDualCarrier

section PointDual

variable {k : Type*} {R : Type w} {Q : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [Quiver.{v} Q] [Finite Q] {M : Type z} [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M]
  [IsScalarTower R (pathAlgebra R Q) M]

/-- Left `pathAlgebra R Qᵒᵖ`-action on `PointDual R Q M` via `(x • φ)(m) = φ(x^{op} • m)`. -/
noncomputable def pointDualActionHom :
    pathAlgebra R Qᵒᵖ →ₐ[R] Module.End R (PointDual R Q M) where
  toFun x :=
    { toFun := fun φ ↦ toPointDual ((ofPointDual φ).comp
        (Algebra.lsmul R R M (opAlgEquiv R Q x).unop))
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun φ ↦ ofPointDual.injective <| LinearMap.ext fun m ↦ by
    change ofPointDual φ ((opAlgEquiv R Q 1).unop • m) = _; simp
  map_mul' x y := LinearMap.ext fun φ ↦ ofPointDual.injective <| LinearMap.ext fun m ↦ by
    change ofPointDual φ ((opAlgEquiv R Q (x * y)).unop • m) =
      ofPointDual φ ((opAlgEquiv R Q y).unop • ((opAlgEquiv R Q x).unop • m))
    rw [map_mul, MulOpposite.unop_mul, mul_smul]
  map_zero' := LinearMap.ext fun φ ↦ ofPointDual.injective <| LinearMap.ext fun m ↦ by
    change ofPointDual φ ((opAlgEquiv R Q 0).unop • m) = 0; simp
  map_add' x y := LinearMap.ext fun φ ↦ ofPointDual.injective <| LinearMap.ext fun m ↦ by
    change ofPointDual φ ((opAlgEquiv R Q (x + y)).unop • m) =
      ofPointDual φ ((opAlgEquiv R Q x).unop • m) + ofPointDual φ ((opAlgEquiv R Q y).unop • m)
    rw [map_add, MulOpposite.unop_add, add_smul, map_add]
  commutes' r := LinearMap.ext fun φ ↦ ofPointDual.injective <| LinearMap.ext fun m ↦ by
    change ofPointDual φ ((opAlgEquiv R Q (algebraMap R _ r)).unop • m) = r • ofPointDual φ m
    rw [AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op, algebraMap_smul,
      map_smul]

noncomputable instance instModulePathAlgebraOpPointDual :
    Module (pathAlgebra R Qᵒᵖ) (PointDual R Q M) :=
  Module.compHom (PointDual R Q M) (pointDualActionHom (R := R) (Q := Q) (M := M)).toRingHom

instance instIsScalarTowerPointDual : IsScalarTower R (pathAlgebra R Qᵒᵖ) (PointDual R Q M) :=
  ⟨fun r x φ ↦ by
    change pointDualActionHom (r • x) φ = r • pointDualActionHom x φ
    rw [map_smul, LinearMap.smul_apply]⟩

@[simp, grind =] theorem ofPointDual_smul (x : pathAlgebra R Qᵒᵖ) (φ : PointDual R Q M) (m : M) :
    ofPointDual (x • φ) m = ofPointDual φ ((opAlgEquiv R Q x).unop • m) := by rfl

@[grind =] theorem ofPointDual_vertexIdempotent_smul (j : Q) (φ : PointDual R Q M) (m : M) :
    ofPointDual ((vertexIdempotent R (Opposite.op j) : pathAlgebra R Qᵒᵖ) • φ) m =
      ofPointDual φ ((vertexIdempotent R j : pathAlgebra R Q) • m) := by
  rw [ofPointDual_smul, opAlgEquiv_vertexIdempotent, MulOpposite.unop_op]

@[grind =] theorem ofPointDual_ofArrow_smul {s t : Q} (a : s ⟶ t) (φ : PointDual R Q M) (m : M) :
    ofPointDual ((ofArrow a.op : pathAlgebra R Qᵒᵖ) • φ) m =
      ofPointDual φ ((ofArrow a : pathAlgebra R Q) • m) := by
  rw [ofPointDual_smul, opAlgEquiv_ofArrow, MulOpposite.unop_op]

/-- Multiplying `m ∈ ℳ n` by `vertexIdempotent R j` lands in `vertexPiece ℳ n j`. -/
theorem vertexIdempotent_smul_mem_vertexPiece {ℳ : ℕ → Submodule R M}
    [SetLike.GradedSMul (grade R Q) ℳ] {i : ℕ} (j : Q) {m : M} (hm : m ∈ ℳ i) :
    (vertexIdempotent R j : pathAlgebra R Q) • m ∈ vertexPiece (R := R) (Q := Q) ℳ i j := by
  rw [mem_vertexPiece_iff, ← mul_smul, vertexIdempotent_mul_self]; refine ⟨rfl, ?_⟩
  simpa only [zero_vadd] using SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ)
    (vertexIdempotent_mem_grade_zero (k := R) j) hm

private noncomputable def projVertexPiece (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (grade R Q) ℳ] (n : ℕ) (j : Q) :
    M →ₗ[R] vertexPiece (R := R) (Q := Q) ℳ n j :=
  ((Algebra.lsmul R R M (vertexIdempotent R j : pathAlgebra R Q)).comp
    ((ℳ n).subtype.comp ((DirectSum.component R ℕ (fun p ↦ ℳ p) n).comp
      (DirectSum.decomposeLinearEquiv ℳ).toLinearMap))).codRestrict _
    fun m ↦ vertexIdempotent_smul_mem_vertexPiece j (DirectSum.decompose ℳ m n).2

/-- Canonical `R`-linear equivalence `e_j^{op} (M^\vee)_i ≃ₗ[R] Module.Dual R (e_j M_{d - i})`. -/
noncomputable def pointDualVertexPieceEquiv (d : ℕ) (ℳ : ℕ → Submodule R M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (grade R Q) ℳ]
    {i : ℕ} (hi : i ≤ d) (j : Q) :
    vertexPiece (R := R) (Q := Qᵒᵖ) (pointDualPiece (R := R) (Q := Q) d ℳ) i (Opposite.op j) ≃ₗ[R]
      Module.Dual R (vertexPiece (R := R) (Q := Q) ℳ (d - i) j) where
  toFun φ := (ofPointDual φ.1).comp (vertexPiece (R := R) (Q := Q) ℳ (d - i) j).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ :=
    ⟨toPointDual (ψ.comp (projVertexPiece ℳ (d - i) j)), by
      rw [mem_vertexPiece_iff, mem_pointDualPiece_of_le hi]
      refine ⟨ofPointDual.injective <| LinearMap.ext fun m ↦ ?_, fun p hp m hm ↦ ?_⟩
      · rw [ofPointDual_vertexIdempotent_smul]
        change ψ (projVertexPiece ℳ (d - i) j ((vertexIdempotent R j : pathAlgebra R Q) • m)) =
          ψ (projVertexPiece ℳ (d - i) j m); congr 1; apply Subtype.ext
        change (vertexIdempotent R j : pathAlgebra R Q) •
          (DirectSum.decompose ℳ ((vertexIdempotent R j : pathAlgebra R Q) • m) (d - i) : M) =
          (vertexIdempotent R j : pathAlgebra R Q) • (DirectSum.decompose ℳ m (d - i) : M)
        induction m using DirectSum.Decomposition.inductionOn ℳ with
        | zero => simp
        | @homogeneous p y =>
          have hy := (vertexIdempotent_smul_mem_vertexPiece (ℳ := ℳ) j y.2).2
          by_cases hp : p = d - i
          · subst hp; rw [DirectSum.decompose_of_mem_same ℳ hy, DirectSum.decompose_of_mem_same ℳ
              y.2, ← mul_smul, vertexIdempotent_mul_self]
          · rw [DirectSum.decompose_of_mem_ne ℳ hy hp, DirectSum.decompose_of_mem_ne ℳ y.2 hp]
        | add _ _ h₁ h₂ =>
          simp only [smul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
            h₁, h₂]
      · change ψ (projVertexPiece ℳ (d - i) j m) = 0
        rw [show projVertexPiece ℳ (d - i) j m = 0 from Subtype.ext (by
          change (vertexIdempotent R j : pathAlgebra R Q) • (DirectSum.decompose ℳ m (d - i) : M)
            = 0
          rw [DirectSum.decompose_of_mem_ne ℳ hm hp, smul_zero]), map_zero]⟩
  left_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext <| ofPointDual.injective <| LinearMap.ext fun m ↦ by
    rw [mem_vertexPiece_iff, mem_pointDualPiece_of_le hi] at hφ
    change ofPointDual φ ((vertexIdempotent R j : pathAlgebra R Q) •
      (DirectSum.decompose ℳ m (d - i) : M)) = ofPointDual φ m
    induction m using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous p y =>
      by_cases hp : p = d - i
      · subst hp; rw [DirectSum.decompose_of_mem_same ℳ y.2]
        simpa only [ofPointDual_vertexIdempotent_smul] using
          congrArg (fun f : PointDual R Q M ↦ ofPointDual f (y : M)) hφ.1
      · rw [DirectSum.decompose_of_mem_ne ℳ y.2 hp, smul_zero, map_zero, hφ.2 p hp y y.2]
    | add _ _ h₁ h₂ =>
      simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, smul_add,
        map_add, h₁, h₂]
  right_inv ψ := LinearMap.ext fun ⟨m, hm⟩ ↦ by
    change ψ (projVertexPiece ℳ (d - i) j m) = ψ ⟨m, hm⟩; congr 1; apply Subtype.ext
    rw [mem_vertexPiece_iff] at hm
    change (vertexIdempotent R j : pathAlgebra R Q) • (DirectSum.decompose ℳ m (d - i) : M) = m
    rw [DirectSum.decompose_of_mem_same ℳ hm.2, hm.1]

@[simp, grind =] theorem pointDualVertexPieceEquiv_apply (d : ℕ) (ℳ : ℕ → Submodule R M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (grade R Q) ℳ] {i : ℕ} (hi : i ≤ d) (j : Q)
    (φ : vertexPiece (R := R) (Q := Qᵒᵖ) (pointDualPiece (R := R) (Q := Q) d ℳ) i (Opposite.op j))
    (m : vertexPiece (R := R) (Q := Q) ℳ (d - i) j) :
    pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ hi j φ m = ofPointDual φ.1 m.1 := by rfl

@[simp, grind =] theorem ofPointDual_pointDualVertexPieceEquiv_symm_of_mem (d : ℕ)
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (grade R Q) ℳ]
    {i : ℕ} (hi : i ≤ d) (j : Q)
    (ψ : Module.Dual R (vertexPiece (R := R) (Q := Q) ℳ (d - i) j))
    (m : vertexPiece (R := R) (Q := Q) ℳ (d - i) j) :
    ofPointDual ((pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ hi j).symm ψ).1 m.1 = ψ m :=
  congrArg (fun f : Module.Dual R _ ↦ f m)
    (LinearEquiv.apply_symm_apply (pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ hi j) ψ)

/-- `PointDual R Q M` inherits `AnnihilatesIdeal (opIdeal I)` whenever `M` annihilates `I`. -/
theorem annihilatesIdeal_pointDual {I : TwoSidedIdeal (pathAlgebra k Q)}
    (hI : AnnihilatesIdeal (R := R) I M) :
    AnnihilatesIdeal (R := R) (opIdeal I) (PointDual R Q M) := fun a ha φ ↦ by
  have hcomm : ∀ z : pathAlgebra k Qᵒᵖ,
      (opAlgEquiv R Q (baseChangeHom (k := k) (Q := Qᵒᵖ) R z)).unop =
        baseChangeHom (k := k) (Q := Q) R (opAlgEquiv k Q z).unop := fun z ↦ by
    induction z using PathAlgebra.induction_linear with
    | zero => simp
    | add _ _ hf hg => simp [map_add, hf, hg]
    | single p c =>
      rw [baseChangeHom_single, single_eq_smul_ofPath, map_smul, opAlgEquiv_ofPath,
        MulOpposite.unop_smul, MulOpposite.unop_op, single_eq_smul_ofPath p c, map_smul,
        opAlgEquiv_ofPath, MulOpposite.unop_smul, MulOpposite.unop_op,
        ← single_eq_smul_ofPath p.ofOp c, baseChangeHom_single, single_eq_smul_ofPath]
  have hle : baseChangeIdeal (R := R) (opIdeal I) ≤
      (baseChangeIdeal (R := R) I).op.comap (opAlgEquiv R Q) := by
    rw [baseChangeIdeal_def, TwoSidedIdeal.map, TwoSidedIdeal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_op_iff, hcomm y]
    exact TwoSidedIdeal.subset_span ⟨(opAlgEquiv k Q y).unop, mem_opIdeal_iff.mp hy, rfl⟩
  have hmem : (opAlgEquiv R Q a).unop ∈ baseChangeIdeal (R := R) I := by
    have h1 := hle ha; rwa [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_op_iff] at h1
  apply ofPointDual.injective; ext m
  rw [ofPointDual_smul, hI _ hmem m, map_zero, map_zero]; rfl

/-- Every vertex piece `e_j^{op} (M^\vee)_i` (`i ≤ d`) is locally free of rank 1 when `e_j M_{d-i}`
is. -/
theorem isLocallyFreeRankOne_pointDualVertexPiece (d : ℕ) (ℳ : ℕ → Submodule R M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (grade R Q) ℳ] {i : ℕ} (hi : i ≤ d) (j : Q)
    (h : IsLocallyFreeRankOne R (vertexPiece (R := R) (Q := Q) ℳ (d - i) j)) :
    IsLocallyFreeRankOne R (vertexPiece (R := R) (Q := Qᵒᵖ)
      (pointDualPiece (R := R) (Q := Q) d ℳ) i (Opposite.op j)) :=
  (isLocallyFreeRankOne_dual h).congr (pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ hi j).symm

/-- A graded `pathAlgebra R Q`-module `(M, ℳ)` is a **truncated strong `R`-point module** of
width `d + 1` for `(Q, I)` if `(M, ℳ)` is weak for `(Q, I)` and `(PointDual R Q M,
pointDualPiece d ℳ)` is weak for `(Qᵒᵖ, opIdeal I)`. -/
def IsTruncatedStrongPointModule (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) : Prop :=
  IsTruncatedWeakPointModule (R := R) I d ℳ ∧
    IsTruncatedWeakPointModule (R := R) (opIdeal I) d (pointDualPiece (R := R) (Q := Q) d ℳ)

theorem isTruncatedStrongPointModule_def (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (ℳ : ℕ → Submodule R M) :
    IsTruncatedStrongPointModule (R := R) I d ℳ = (IsTruncatedWeakPointModule (R := R) I d ℳ ∧
      IsTruncatedWeakPointModule (R := R) (opIdeal I) d (pointDualPiece (R := R) (Q := Q) d ℳ)) :=
  (rfl)

@[simp, grind =] theorem isTruncatedStrongPointModule_iff (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) (ℳ : ℕ → Submodule R M) :
    IsTruncatedStrongPointModule (R := R) I d ℳ ↔ IsTruncatedWeakPointModule (R := R) I d ℳ ∧
      IsTruncatedWeakPointModule (R := R) (opIdeal I) d (pointDualPiece (R := R) (Q := Q) d ℳ) :=
  Iff.rfl

/-- Characterization of strong point modules: weak + reversed dual generated in degree `0`. -/
theorem isTruncatedStrongPointModule_iff_weak_and_dual_gen
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (ℳ : ℕ → Submodule R M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (grade R Q) ℳ] :
    IsTruncatedStrongPointModule (R := R) I d ℳ ↔
      IsTruncatedWeakPointModule (R := R) I d ℳ ∧
        IsGeneratedInDegreeZero (R := R) (Q := Qᵒᵖ) (pointDualPiece (R := R) (Q := Q) d ℳ) :=
  ⟨fun ⟨hw, hdw⟩ ↦ ⟨hw, hdw.2.1⟩, fun ⟨hw, hgen⟩ ↦
    ⟨hw, annihilatesIdeal_pointDual hw.1, hgen, fun i hi ⟨v⟩ ↦
      isLocallyFreeRankOne_pointDualVertexPiece d ℳ hi v (hw.2.2.1 (d - i) (Nat.sub_le d i) v),
      fun _ hi ↦ pointDualPiece_eq_bot_of_gt hi ℳ⟩⟩

end PointDual

/-! ### 3. Auxiliary quiver representations and weighted/unweighted auxiliary quivers -/

section AuxQuiverPath

variable {Q : Type u} [Quiver.{v} Q] {d : ℕ}

/-- Forget the level tags of a path in `AuxiliaryQuiver Q d` to obtain a path in `Q`. -/
@[expose] def forgetAuxPath : ∀ {u v : AuxiliaryQuiver Q d}, Path u v → Path u.vertex v.vertex
  | _, _, .nil => .nil
  | _, _, .cons p e => (forgetAuxPath p).cons e.2

@[simp, grind =] theorem forgetAuxPath_nil (u : AuxiliaryQuiver Q d) :
    forgetAuxPath (Path.nil : Path u u) = Path.nil := by simp [forgetAuxPath]

@[simp, grind =] theorem forgetAuxPath_cons {u v w : AuxiliaryQuiver Q d}
    (p : Path u v) (e : v ⟶ w) :
    forgetAuxPath (p.cons e) = (forgetAuxPath p).cons e.2 := by simp [forgetAuxPath]

@[simp, grind =] theorem forgetAuxPath_comp {u v w : AuxiliaryQuiver Q d}
    (p : Path u v) (q : Path v w) :
    forgetAuxPath (p.comp q) = (forgetAuxPath p).comp (forgetAuxPath q) := by
  induction q <;> simp [Path.comp_cons, *]

@[simp, grind =] theorem length_forgetAuxPath {u v : AuxiliaryQuiver Q d} (p : Path u v) :
    (forgetAuxPath p).length = p.length := by induction p <;> simp [*]

end AuxQuiverPath

section AuxQuiverRep

variable {k : Type*} {R : Type w} {Q : Type u} [CommRing k] [CommRing R] [Algebra k R]
  [Quiver.{v} Q] [Finite Q] {M : Type z} [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M]
  [IsScalarTower R (pathAlgebra R Q) M] (d : ℕ) (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]

/-- Endomorphism assigned to a path `p : u ⟶ v` in `AuxiliaryQuiver Q d` on `(M, ℳ)`. -/
noncomputable def auxPathEnd (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) :
    Module.End R M :=
  (Algebra.lsmul R R M (ofPath ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩ :
    pathAlgebra R Q)).comp ((ℳ x.1.level.val).subtype.comp
      ((DirectSum.component R ℕ (fun n ↦ ℳ n) x.1.level.val).comp
        (DirectSum.decomposeLinearEquiv ℳ).toLinearMap))

@[simp, grind =] theorem auxPathEnd_apply (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d))
    (m : M) : auxPathEnd (R := R) (Q := Q) d ℳ x m =
      (ofPath ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩ : pathAlgebra R Q) •
        (DirectSum.decompose ℳ m x.1.level.val : M) := by rfl

private theorem auxPathEnd_hone (htrunc : ∀ i, d < i → ℳ i = ⊥) :
    let _ := Fintype.ofFinite (AuxiliaryQuiver Q d)
    ∑ u : AuxiliaryQuiver Q d, auxPathEnd (R := R) (Q := Q) d ℳ ⟨u, u, Path.nil⟩ = 1 := by
  let _ := Fintype.ofFinite (AuxiliaryQuiver Q d); let _ := Fintype.ofFinite Q
  refine LinearMap.ext fun m ↦ ?_; rw [LinearMap.sum_apply, one_apply_eq_self]
  rw [show ∑ u : AuxiliaryQuiver Q d, auxPathEnd (R := R) (Q := Q) d ℳ ⟨u, u, Path.nil⟩ m =
      ∑ i : Fin (d + 1), ∑ v : Q, (vertexIdempotent R v : pathAlgebra R Q) •
        (DirectSum.decompose ℳ m i.val : M) by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv (AuxiliaryQuiver.equivProd Q d) _ _
      fun u ↦ by rw [auxPathEnd_apply, forgetAuxPath_nil, vertexIdempotent_eq_ofPath]; rfl]
  simp only [← Finset.sum_smul, ← one_def, one_smul]; classical
  have hsub : (DirectSum.decompose ℳ m).support ⊆ Finset.image (Fin.val : Fin (d + 1) → ℕ)
      Finset.univ := fun n hn ↦ by
    have hne := Submodule.coe_eq_zero.not.mpr ((DFinsupp.mem_support_toFun _ _).mp hn)
    exact Finset.mem_image.mpr ⟨⟨n, Nat.lt_succ_of_le (by
      by_contra hgt; exact hne ((Submodule.mem_bot R).mp
        (htrunc n (by omega) ▸ (DirectSum.decompose ℳ m n).2)))⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_image (f := fun n ↦ (DirectSum.decompose ℳ m n : M))
      (g := (Fin.val : Fin (d + 1) → ℕ)) (fun _ _ _ _ h ↦ Fin.ext h),
    ← Finset.sum_subset hsub fun n _ hns ↦ by
      simp [show DirectSum.decompose ℳ m n = 0 by simpa [DFinsupp.mem_support_toFun] using hns]]
  exact DirectSum.sum_support_decompose ℳ m

variable [SetLike.GradedSMul (grade R Q) ℳ]

omit [IsScalarTower R (pathAlgebra R Q) M] in
private theorem auxPathEnd_mem_target (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d))
    (m : M) : (ofPath ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩ : pathAlgebra R Q) •
      (DirectSum.decompose ℳ m x.1.level.val : M) ∈ ℳ x.2.1.level.val := by
  rw [show x.2.1.level.val = (forgetAuxPath x.2.2).length + x.1.level.val by
    have := AuxiliaryQuiver.level_target_eq x.2.2; rw [length_forgetAuxPath]; omega]
  exact SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ)
    (ofPath_mem_grade_of_length (x := ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩) rfl)
    (DirectSum.decompose ℳ m x.1.level.val).2

private theorem auxPathEnd_hcomp {a b c : AuxiliaryQuiver Q d} (p : Path a b) (q : Path c a) :
    auxPathEnd (R := R) (Q := Q) d ℳ ⟨a, b, p⟩ * auxPathEnd (R := R) (Q := Q) d ℳ ⟨c, a, q⟩ =
      auxPathEnd (R := R) (Q := Q) d ℳ ⟨c, b, q.comp p⟩ :=
  LinearMap.ext fun m ↦ by
    rw [mul_apply_eq_comp, auxPathEnd_apply, auxPathEnd_apply, auxPathEnd_apply,
      DirectSum.decompose_of_mem_same ℳ (auxPathEnd_mem_target d ℳ ⟨c, a, q⟩ m),
      smul_smul, ofPath_mul_ofPath_of_comp, forgetAuxPath_comp]

private theorem auxPathEnd_hzero {x y : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)}
    (h : y.2.1 ≠ x.1) :
    auxPathEnd (R := R) (Q := Q) d ℳ x * auxPathEnd (R := R) (Q := Q) d ℳ y = 0 :=
  LinearMap.ext fun m ↦ by
    rw [mul_apply_eq_comp, auxPathEnd_apply, auxPathEnd_apply, LinearMap.zero_apply]
    have hmem := auxPathEnd_mem_target d ℳ y m
    by_cases hlev : y.2.1.level.val = x.1.level.val
    · rw [hlev] at hmem; rw [DirectSum.decompose_of_mem_same ℳ hmem, smul_smul,
        ofPath_mul_ofPath_of_not_composable (x := ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩)
          (y := ⟨y.1.vertex, y.2.1.vertex, forgetAuxPath y.2.2⟩)
          (fun hv ↦ h (AuxiliaryQuiver.ext (Fin.ext hlev) hv)), zero_smul]
    · rw [DirectSum.decompose_of_mem_ne ℳ hmem hlev, smul_zero]

/-- Canonical `R`-algebra homomorphism `RQ^{(d)} →ₐ[R] End_R(M)` making any width `d + 1` graded
`RQ`-module `(M, ℳ)` into a representation of `AuxiliaryQuiver Q d`. -/
noncomputable def auxActionAlgHom (htrunc : ∀ i, d < i → ℳ i = ⊥) :
    pathAlgebra R (AuxiliaryQuiver Q d) →ₐ[R] Module.End R M :=
  liftAlgHom R (auxPathEnd (R := R) (Q := Q) d ℳ)
    (auxPathEnd_hcomp d ℳ) (auxPathEnd_hzero d ℳ) (auxPathEnd_hone d ℳ htrunc)

@[simp, grind =] theorem auxActionAlgHom_ofPath (htrunc : ∀ i, d < i → ℳ i = ⊥)
    (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) (m : M) :
    auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc (ofPath x) m =
      (ofPath ⟨x.1.vertex, x.2.1.vertex, forgetAuxPath x.2.2⟩ : pathAlgebra R Q) •
        (DirectSum.decompose ℳ m x.1.level.val : M) := by
  rw [auxActionAlgHom, liftAlgHom_ofPath, auxPathEnd_apply]

@[simp, grind =] theorem auxActionAlgHom_vertexIdempotent (htrunc : ∀ i, d < i → ℳ i = ⊥)
    (i : Fin (d + 1)) (v : Q) (m : M) :
    auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc (vertexIdempotent R (auxVertex i v)) m =
      (vertexIdempotent R v : pathAlgebra R Q) • (DirectSum.decompose ℳ m i.val : M) := by
  rw [vertexIdempotent_eq_ofPath, auxActionAlgHom_ofPath, forgetAuxPath_nil,
    ← vertexIdempotent_eq_ofPath]; rfl

@[grind =] theorem auxActionAlgHom_ofArrow (htrunc : ∀ i, d < i → ℳ i = ⊥)
    (j : Fin d) {s t : Q} (a : s ⟶ t) (m : M) :
    auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc (ofArrow (auxArrow (d := d) j a)) m =
      (ofArrow a : pathAlgebra R Q) • (DirectSum.decompose ℳ m j.val : M) := by
  rw [ofArrow_eq_ofPath, auxActionAlgHom_ofPath, ofArrow_eq_ofPath]
  change (ofPath ⟨s, t, forgetAuxPath (Path.nil.cons (auxArrow (d := d) j a))⟩ :
    pathAlgebra R Q) • (DirectSum.decompose ℳ m j.val : M) = _
  rw [forgetAuxPath_cons, forgetAuxPath_nil]; rfl

omit [Finite Q] in
private theorem shiftEndoPow_vertexIdempotent_zero (r : ℕ) (hr : r ≤ d) (s : Q) :
    shiftEndoPow R Q d r (vertexIdempotent R (auxVertex (0 : Fin (d + 1)) s)) =
      vertexIdempotent R (auxVertex ⟨r, by omega⟩ s) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih (by omega),
      shiftEndo_vertexIdempotent_of_lt R Q d (by dsimp; omega)]

omit [Finite Q] in
private theorem shiftEndoPow_ofArrow_zero (r : ℕ) (hr : r < d) {b c : Q} (e : b ⟶ c) :
    shiftEndoPow R Q d r (ofArrow (auxArrow (d := d) ⟨0, by omega⟩ e)) =
      (ofArrow (auxArrow (d := d) ⟨r, hr⟩ e) : pathAlgebra R (AuxiliaryQuiver Q d)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih (by omega),
      shiftEndo_ofArrow_of_lt R Q d (by dsimp; omega)]

@[grind =] theorem auxActionAlgHom_liftTotalPath (htrunc : ∀ i, d < i → ℳ i = ⊥)
    (r : ℕ) (p : TauCeti.Quiver.TotalPath Q) (h : r + p.2.2.length ≤ d) (m : M) :
    auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc
        (ofPath (AuxiliaryQuiver.liftTotalPath d r p h)) m =
      (ofPath p : pathAlgebra R Q) • (DirectSum.decompose ℳ m r : M) := by
  obtain ⟨s, t, q⟩ := p
  induction q generalizing m with
  | nil =>
    have h0 := shiftEndoPow_liftTotalPath R Q d 0 r ⟨s, s, Path.nil⟩
      (by change 0 + r + (Path.nil : Path s s).length ≤ d; simpa using h)
    simp only [zero_add] at h0
    rw [← h0, ← unwrapPath_of_le R Q d (x := ⟨s, s, Path.nil⟩) (Nat.zero_le d),
      ← unwrapElement_ofPath, ← vertexIdempotent_eq_ofPath, unwrapElement_vertexIdempotent,
      shiftEndoPow_vertexIdempotent_zero d r (by simpa using h) s,
      auxActionAlgHom_vertexIdempotent, vertexIdempotent_eq_ofPath]
  | @cons b c q e ih =>
    have hlen : r + q.length + 1 ≤ d := by
      change r + (q.cons e).length ≤ d at h; simp only [Path.length_cons] at h; omega
    have hq0 : (⟨s, b, q⟩ : TauCeti.Quiver.TotalPath Q).2.2.length ≤ d := by
      change q.length ≤ d; omega
    have he1 : (⟨b, c, e.toPath⟩ : TauCeti.Quiver.TotalPath Q).2.2.length ≤ d := by
      change e.toPath.length ≤ d; rw [Path.length_toPath]; omega
    have hce : (⟨s, c, q.cons e⟩ : TauCeti.Quiver.TotalPath Q).2.2.length ≤ d := by
      change (q.cons e).length ≤ d; simp only [Path.length_cons]; omega
    have hmul : unwrapElement R Q d (ofPath ⟨b, c, e.toPath⟩ * ofPath ⟨s, b, q⟩) =
        shiftEndoPow R Q d q.length (unwrapPath R Q d ⟨b, c, e.toPath⟩) *
          unwrapPath R Q d ⟨s, b, q⟩ := by
      rw [unwrapElement_mul_of_mem_grade R Q d (ofPath_mem_grade_of_length rfl)
        (ofPath_mem_grade_of_length rfl), unwrapElement_ofPath, unwrapElement_ofPath]
    rw [ofPath_mul_ofPath_of_comp, Path.comp_toPath_eq_cons, unwrapElement_ofPath,
      unwrapPath_of_le R Q d hce, unwrapPath_of_le R Q d he1, unwrapPath_of_le R Q d hq0] at hmul
    have hshift := congrArg (shiftEndoPow R Q d r) hmul
    rw [map_mul, shiftEndoPow_liftTotalPath R Q d 0 r ⟨s, c, q.cons e⟩
        (by change 0 + r + (q.cons e).length ≤ d; simp only [Path.length_cons]; omega),
      shiftEndoPow_liftTotalPath R Q d 0 r ⟨s, b, q⟩ (by change 0 + r + q.length ≤ d; omega),
      ← shiftEndoPow_add, shiftEndoPow_liftTotalPath R Q d 0 (r + q.length) ⟨b, c, e.toPath⟩
        (by change 0 + (r + q.length) + e.toPath.length ≤ d; rw [Path.length_toPath]; omega)]
        at hshift
    simp only [zero_add] at hshift
    rw [show (ofPath (AuxiliaryQuiver.liftTotalPath d r ⟨s, c, q.cons e⟩ h) :
        pathAlgebra R (AuxiliaryQuiver Q d)) =
        ofPath (AuxiliaryQuiver.liftTotalPath d (r + q.length) ⟨b, c, e.toPath⟩
          (by change r + q.length + e.toPath.length ≤ d; rw [Path.length_toPath]; omega)) *
          ofPath (AuxiliaryQuiver.liftTotalPath d r ⟨s, b, q⟩ (by change r + q.length ≤ d; omega))
          from hshift,
      map_mul, mul_apply_eq_comp, ih m (by change r + q.length ≤ d; omega)]
    have he_arrow : ofPath (AuxiliaryQuiver.liftTotalPath d (r + q.length) ⟨b, c, e.toPath⟩
        (by change r + q.length + e.toPath.length ≤ d; rw [Path.length_toPath]; omega)) =
        (ofArrow (auxArrow (d := d) ⟨r + q.length, by omega⟩ e) :
          pathAlgebra R (AuxiliaryQuiver Q d)) := by
      have h0 := shiftEndoPow_liftTotalPath R Q d 0 (r + q.length) ⟨b, c, e.toPath⟩
        (by change 0 + (r + q.length) + e.toPath.length ≤ d; rw [Path.length_toPath]; omega)
      simp only [zero_add] at h0; rw [← h0, ← unwrapPath_of_le R Q d he1, ← unwrapElement_ofPath,
        ← ofArrow_eq_ofPath, unwrapElement_ofArrow R Q d (by omega) e,
        shiftEndoPow_ofArrow_zero d (r + q.length) (by omega) e]
    rw [he_arrow, auxActionAlgHom_ofArrow]
    have hmem : (ofPath ⟨s, b, q⟩ : pathAlgebra R Q) • (DirectSum.decompose ℳ m r : M) ∈
        ℳ (r + q.length) := by
      rw [Nat.add_comm]
      exact SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ)
        (ofPath_mem_grade_of_length (x := ⟨s, b, q⟩) rfl) (DirectSum.decompose ℳ m r).2
    rw [DirectSum.decompose_of_mem_same ℳ hmem, smul_smul, ofArrow_mul_ofPath]

/-- The canonical `pathAlgebra R (AuxiliaryQuiver Q d)`-module structure on a width `d + 1` graded
`RQ`-module `(M, ℳ)`. -/
@[instance_reducible] noncomputable def auxModule (htrunc : ∀ i, d < i → ℳ i = ⊥) :
    Module (pathAlgebra R (AuxiliaryQuiver Q d)) M :=
  Module.compHom M (auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc).toRingHom

/-- On width `d + 1` graded `RQ`-modules `(M, ℳ)` and `(N, 𝒩)`, an `R`-linear map `f : M →ₗ[R] N`
is a graded `RQ`-module homomorphism iff it is `RQ^{(d)}`-linear for `auxActionAlgHom`. -/
theorem isGradedHom_iff_auxLinear (htruncM : ∀ i, d < i → ℳ i = ⊥)
    {N : Type*} [AddCommGroup N] [Module R N] [Module (pathAlgebra R Q) N]
    [IsScalarTower R (pathAlgebra R Q) N] (𝒩 : ℕ → Submodule R N) [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul (grade R Q) 𝒩] (htruncN : ∀ i, d < i → 𝒩 i = ⊥) (f : M →ₗ[R] N) :
    ((∀ i, ∀ m ∈ ℳ i, f m ∈ 𝒩 i) ∧ (∀ (a : pathAlgebra R Q) (m : M), f (a • m) = a • f m)) ↔
      ∀ (x : pathAlgebra R (AuxiliaryQuiver Q d)) (m : M),
        f (auxActionAlgHom (R := R) (Q := Q) d ℳ htruncM x m) =
          auxActionAlgHom (R := R) (Q := Q) d 𝒩 htruncN x (f m) := by
  constructor
  · rintro ⟨hgr, hlin⟩ x m
    have hdec : ∀ (n : ℕ) (y : M),
        f (DirectSum.decompose ℳ y n : M) = (DirectSum.decompose 𝒩 (f y) n : N) := fun n y ↦ by
      induction y using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | @homogeneous p z =>
        by_cases hp : p = n
        · subst hp; rw [DirectSum.decompose_of_mem_same ℳ z.2,
            DirectSum.decompose_of_mem_same 𝒩 (hgr _ _ z.2)]
        · rw [DirectSum.decompose_of_mem_ne ℳ z.2 hp, map_zero,
            DirectSum.decompose_of_mem_ne 𝒩 (hgr _ _ z.2) hp]
      | add _ _ h₁ h₂ =>
        simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, h₁, h₂]
    induction x using PathAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | single p c =>
      rw [single_eq_smul_ofPath, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul, auxActionAlgHom_ofPath, auxActionAlgHom_ofPath, hlin, hdec]
  · intro haux; let _ := Fintype.ofFinite Q
    have hgr : ∀ i, ∀ m ∈ ℳ i, f m ∈ 𝒩 i := fun i m hm ↦ by
      by_cases hi : i ≤ d
      · rw [← show ∑ v : Q, auxActionAlgHom (R := R) (Q := Q) d ℳ htruncM
            (vertexIdempotent R (auxVertex ⟨i, by omega⟩ v)) m = m by
          simp only [auxActionAlgHom_vertexIdempotent, DirectSum.decompose_of_mem_same ℳ hm,
            ← Finset.sum_smul, ← one_def, one_smul], map_sum]
        refine Submodule.sum_mem _ fun v _ ↦ ?_
        rw [haux, auxActionAlgHom_vertexIdempotent]
        exact (vertexIdempotent_smul_mem_vertexPiece (ℳ := 𝒩) v
          (DirectSum.decompose 𝒩 (f m) i).2).2
      · rw [htruncM i (by omega), Submodule.mem_bot] at hm; rw [hm, map_zero]; exact (𝒩 i).zero_mem
    refine ⟨hgr, fun a m ↦ ?_⟩
    have hpath : ∀ (p : TauCeti.Quiver.TotalPath Q) (n : ℕ) (y : M), y ∈ ℳ n →
        f ((ofPath p : pathAlgebra R Q) • y) = (ofPath p : pathAlgebra R Q) • f y :=
      fun p n y hy ↦ by
        by_cases hle : n + p.2.2.length ≤ d
        · simpa only [auxActionAlgHom_liftTotalPath, DirectSum.decompose_of_mem_same ℳ hy,
            DirectSum.decompose_of_mem_same 𝒩 (hgr _ _ hy)] using
            haux (ofPath (AuxiliaryQuiver.liftTotalPath d n p hle)) y
        · have hM := SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ)
            (ofPath_mem_grade_of_length (x := p) rfl) hy
          have hN := SetLike.GradedSMul.smul_mem (A := grade R Q) (B := 𝒩)
            (ofPath_mem_grade_of_length (x := p) rfl) (hgr _ _ hy)
          rw [vadd_eq_add] at hM hN; rw [htruncM _ (by omega), Submodule.mem_bot] at hM
          rw [htruncN _ (by omega), Submodule.mem_bot] at hN; rw [hM, map_zero, hN]
    induction a using PathAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [add_smul, map_add, ha, hb]
    | single p c =>
      rw [single_eq_smul_ofPath, smul_assoc, smul_assoc, map_smul]; congr 1
      induction m using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | @homogeneous n y => exact hpath p n y y.2
      | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]

/-- Action of `τ^r(f^{(d)})` under `auxActionAlgHom`: on `ℳ r` it equals `f • -` when `n + r ≤ d`,
and vanishes otherwise. -/
theorem auxActionAlgHom_shiftEndoPow_unwrapElement (htrunc : ∀ i, d < i → ℳ i = ⊥)
    {n : ℕ} (r : ℕ) {f : pathAlgebra R Q} (hf : f ∈ grade R Q n) (m : M) :
    auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc
        (shiftEndoPow R Q d r (unwrapElement R Q d f)) m =
      if n + r ≤ d then f • (DirectSum.decompose ℳ m r : M) else 0 := by
  by_cases hnr : n + r ≤ d
  · simp only [hnr, ↓reduceIte]; rw [grade_eq_span_range] at hf
    induction hf using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨⟨p, hp⟩, rfl⟩ := hy; dsimp only at hp ⊢
      rw [unwrapElement_ofPath, unwrapPath_of_le R Q d (by omega),
        shiftEndoPow_liftTotalPath R Q d 0 r p (by omega), auxActionAlgHom_liftTotalPath, zero_add]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_smul, ih₁, ih₂]
    | smul _ _ _ ih => simp only [map_smul, LinearMap.smul_apply, smul_assoc, ih]
  · simp only [hnr, ↓reduceIte]
    rw [shiftEndoPow_unwrapElement_eq_zero_of_lt R Q d (by omega) hf, map_zero,
      LinearMap.zero_apply]

/-- **Unwrapped-ideal annihilation** (`cor.pt_mod_aux_quiv_rep_with_relns`): if `(M, ℳ)`
annihilates `I`, then its `RQ^{(d)}`-module structure annihilates `unwrapIdeal R Q d I_R`. -/
theorem annihilates_unwrapIdeal (htrunc : ∀ i, d < i → ℳ i = ⊥)
    {I : TwoSidedIdeal (pathAlgebra k Q)} (hI : AnnihilatesIdeal (R := R) I M) :
    ∀ y ∈ unwrapIdeal R Q d (baseChangeIdeal (R := R) I), ∀ m : M,
      auxActionAlgHom (R := R) (Q := Q) d ℳ htrunc y m = 0 := by
  intro y hy; rw [unwrapIdeal_def] at hy
  induction hy using TwoSidedIdeal.span_induction with
  | mem _ hx =>
    obtain ⟨n, r, f, hfI, hfn, hnr, rfl⟩ := hx; intro m
    rw [auxActionAlgHom_shiftEndoPow_unwrapElement d ℳ htrunc r hfn m]
    simp only [hnr, ↓reduceIte, hI f hfI]
  | zero => intro _; simp
  | add _ _ _ _ ihx ihz => intro m; simp only [map_add, LinearMap.add_apply, ihx, ihz, add_zero]
  | neg _ _ ihx => intro m; simp only [map_neg, LinearMap.neg_apply, ihx, neg_zero]
  | left_absorb _ _ _ ihx => intro m; rw [map_mul, mul_apply_eq_comp, ihx, map_zero]
  | right_absorb _ _ _ ihx => intro m; rw [map_mul, mul_apply_eq_comp, ihx]

end AuxQuiverRep

section WeightedAuxQuiver

variable {R : Type w} {Q : Type u} [CommRing R] [Quiver.{v} Q] [Finite Q] {M : Type z}
  [AddCommGroup M] [Module R M] [Module (pathAlgebra R Q) M] [IsScalarTower R (pathAlgebra R Q) M]

/-- A choice of `R`-linear trivializations `ψ_{i, j} : e_j M_i ≃ₗ[R] R` for `0 ≤ i ≤ d`. -/
abbrev VertexTriv (d : ℕ) (ℳ : ℕ → Submodule R M) : Type _ :=
  ∀ (i : Fin (d + 1)) (j : Q), vertexPiece (R := R) (Q := Q) ℳ i.val j ≃ₗ[R] R

/-- Transition unit `u_{i, j} ∈ Rˣ` relating two trivializations `ψ` and `ψ'` of `e_j M_i`. -/
noncomputable def gaugeUnit {d : ℕ} {ℳ : ℕ → Submodule R M}
    (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ) (i : Fin (d + 1)) (j : Q) : Rˣ where
  val := ψ' i j ((ψ i j).symm 1)
  inv := ψ i j ((ψ' i j).symm 1)
  val_inv := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul,
      (show ψ i j ((ψ' i j).symm 1) • (ψ i j).symm 1 = (ψ' i j).symm 1 from
        (ψ i j).injective (by simp)), LinearEquiv.apply_symm_apply]
  inv_val := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul,
      (show ψ' i j ((ψ i j).symm 1) • (ψ' i j).symm 1 = (ψ i j).symm 1 from
        (ψ' i j).injective (by simp)), LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem gaugeUnit_val {d : ℕ} {ℳ : ℕ → Submodule R M}
    (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ) (i : Fin (d + 1)) (j : Q) :
    (gaugeUnit ψ ψ' i j : R) = ψ' i j ((ψ i j).symm 1) := by rfl

@[simp, grind =] theorem gaugeUnit_inv_val {d : ℕ} {ℳ : ℕ → Submodule R M}
    (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ) (i : Fin (d + 1)) (j : Q) :
    (((gaugeUnit ψ ψ' i j)⁻¹ : Rˣ) : R) = ψ i j ((ψ' i j).symm 1) := by rfl

variable {d : ℕ} {ℳ : ℕ → Submodule R M} [SetLike.GradedSMul (grade R Q) ℳ]

/-- Multiplying an element of `vertexPiece ℳ i s` by `a : s ⟶ t` lands in
`vertexPiece ℳ (i + 1) t`. -/
theorem ofArrow_smul_mem_vertexPiece {i : ℕ} {s t : Q} (a : s ⟶ t) {m : M}
    (hm : m ∈ vertexPiece (R := R) (Q := Q) ℳ i s) :
    (ofArrow a : pathAlgebra R Q) • m ∈ vertexPiece (R := R) (Q := Q) ℳ (i + 1) t := by
  rw [mem_vertexPiece_iff, ← mul_smul, vertexIdempotent_mul_ofArrow_self]; refine ⟨rfl, ?_⟩
  simpa only [vadd_eq_add, add_comm 1] using SetLike.GradedSMul.smul_mem
    (A := grade R Q) (B := ℳ) (ofArrow_mem_grade_one (k := R) a) hm.2

/-- Arrow weight `r_{k+1}(a) = ψ_{k+1, t}(a • ψ_{k, s}⁻¹(1))` of `a : s ⟶ t` at step `k : Fin d`. -/
noncomputable def auxWeight (ψ : VertexTriv (R := R) (Q := Q) d ℳ) (k : Fin d) {s t : Q}
    (a : s ⟶ t) : R :=
  ψ k.succ t ⟨(ofArrow a : pathAlgebra R Q) • ((ψ k.castSucc s).symm 1 : M),
    ofArrow_smul_mem_vertexPiece a ((ψ k.castSucc s).symm 1).2⟩

/-- Action of `a : s ⟶ t` on `m ∈ e_s M_k` in coordinates `ψ` is multiplication by
`auxWeight ψ k a`. -/
theorem auxWeight_action (ψ : VertexTriv (R := R) (Q := Q) d ℳ) (k : Fin d) {s t : Q} (a : s ⟶ t)
    (m : vertexPiece (R := R) (Q := Q) ℳ k.castSucc.val s) :
    ψ k.succ t ⟨(ofArrow a : pathAlgebra R Q) • (m : M), ofArrow_smul_mem_vertexPiece a m.2⟩ =
      auxWeight ψ k a * ψ k.castSucc s m := by
  have hm1 : m = ψ k.castSucc s m • (ψ k.castSucc s).symm 1 := (ψ k.castSucc s).injective (by simp)
  have hval : (⟨(ofArrow a : pathAlgebra R Q) • (m : M), ofArrow_smul_mem_vertexPiece a m.2⟩ :
      vertexPiece (R := R) (Q := Q) ℳ k.succ.val t) =
      ψ k.castSucc s m • ⟨(ofArrow a : pathAlgebra R Q) • ((ψ k.castSucc s).symm 1 : M),
        ofArrow_smul_mem_vertexPiece a ((ψ k.castSucc s).symm 1).2⟩ := Subtype.ext <| by
    change (ofArrow a : pathAlgebra R Q) • (m : M) =
      ψ k.castSucc s m • ((ofArrow a : pathAlgebra R Q) • ((ψ k.castSucc s).symm 1 : M))
    rw [show (m : M) = ψ k.castSucc s m • ((ψ k.castSucc s).symm 1 : M) from
      congrArg Subtype.val hm1, smul_comm]
  rw [hval, map_smul, smul_eq_mul, mul_comm]; rfl

/-- Changing trivializations `ψ` to `ψ'` scales `auxWeight` by the transition units:
`auxWeight ψ' k a = u_{k+1, t} * auxWeight ψ k a * u_{k, s}⁻¹`. -/
theorem auxWeight_gauge (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ) (k : Fin d) {s t : Q}
    (a : s ⟶ t) : auxWeight ψ' k a = (gaugeUnit ψ ψ' k.succ t : R) * auxWeight ψ k a *
      (((gaugeUnit ψ ψ' k.castSucc s)⁻¹ : Rˣ) : R) := by
  have hlin : ∀ (i : Fin (d + 1)) (j : Q) (m : vertexPiece (R := R) (Q := Q) ℳ i.val j),
      ψ' i j m = (gaugeUnit ψ ψ' i j : R) * ψ i j m := fun i j m ↦ by
    have hrep : m = ψ i j m • (ψ i j).symm 1 := (ψ i j).injective (by simp)
    conv_lhs => rw [hrep]
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  change ψ' k.succ t ⟨(ofArrow a : pathAlgebra R Q) • ((ψ' k.castSucc s).symm 1 : M),
    ofArrow_smul_mem_vertexPiece a ((ψ' k.castSucc s).symm 1).2⟩ = _
  rw [hlin k.succ t, auxWeight_action ψ k a ((ψ' k.castSucc s).symm 1), mul_assoc]; rfl

/-- Nonvanishing of `auxWeight ψ k a` is independent of the choice of trivializations `ψ`. -/
theorem auxWeight_ne_zero_iff (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ) (k : Fin d) {s t : Q}
    (a : s ⟶ t) : auxWeight ψ' k a ≠ 0 ↔ auxWeight ψ k a ≠ 0 := by
  rw [auxWeight_gauge ψ ψ' k a]
  exact not_congr (((gaugeUnit ψ ψ' k.castSucc s)⁻¹.isUnit.mul_left_eq_zero).trans
    (gaugeUnit ψ ψ' k.succ t).isUnit.mul_right_eq_zero)

/-- The unweighted auxiliary quiver `Q_M` attached to `(M, ℳ)` with trivializations `ψ`: arrows
`(k, s) ⟶ (k + 1, t)` are arrows `a : s ⟶ t` of `Q` with `auxWeight ψ k a ≠ 0`. -/
@[ext] structure ModuleAuxQuiver (_ψ : VertexTriv (R := R) (Q := Q) d ℳ) : Type u where
  /-- The underlying vertex in `AuxiliaryQuiver Q d`. -/
  toAux : AuxiliaryQuiver Q d

instance instQuiverModuleAuxQuiver (ψ : VertexTriv (R := R) (Q := Q) d ℳ) :
    Quiver.{v} (ModuleAuxQuiver ψ) where
  Hom u v := {e : u.toAux ⟶ v.toAux //
    auxWeight ψ ⟨u.toAux.level.val, by have := e.1.down; dsimp only at this; omega⟩ e.2 ≠ 0}

/-- Changing trivializations `ψ` to `ψ'` preserves the arrows of `ModuleAuxQuiver` identically. -/
def moduleAuxQuiverChangeTriv (ψ ψ' : VertexTriv (R := R) (Q := Q) d ℳ)
    (u v : AuxiliaryQuiver Q d) :
    ((ModuleAuxQuiver.mk u : ModuleAuxQuiver ψ) ⟶ ModuleAuxQuiver.mk v) ≃
      ((ModuleAuxQuiver.mk u : ModuleAuxQuiver ψ') ⟶ ModuleAuxQuiver.mk v) :=
  ⟨fun e ↦ ⟨e.1, (auxWeight_ne_zero_iff ψ ψ' _ e.1.2).mpr e.2⟩,
   fun e ↦ ⟨e.1, (auxWeight_ne_zero_iff ψ ψ' _ e.1.2).mp e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable [DirectSum.Decomposition ℳ]

/-- The dual trivializations `η_{i, j} : e_j^{op} (M^\vee)_i ≃ₗ[R] R` induced by `ψ`. -/
noncomputable def dualTriv (ψ : VertexTriv (R := R) (Q := Q) d ℳ) :
    VertexTriv (R := R) (Q := Qᵒᵖ) d (pointDualPiece (R := R) (Q := Q) d ℳ) := fun i j ↦
  (pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ (Nat.le_of_lt_succ i.isLt) j.unop).trans
    (((ψ ⟨d - i.val, by omega⟩ j.unop).symm.dualMap).trans (LinearMap.ringLmapEquivSelf R R R))

@[simp, grind =] theorem dualTriv_apply (ψ : VertexTriv (R := R) (Q := Q) d ℳ) (i : Fin (d + 1))
    (j : Q) (φ : vertexPiece (R := R) (Q := Qᵒᵖ) (pointDualPiece (R := R) (Q := Q) d ℳ) i.val
      (Opposite.op j)) :
    dualTriv ψ i (Opposite.op j) φ =
      ofPointDual φ.1 ((ψ ⟨d - i.val, by omega⟩ j).symm 1 : M) := by rfl

/-- `PointDual R Q M` with reversed grading `pointDualPiece d ℳ` respects `grade R Qᵒᵖ`. -/
instance instGradedSMulPointDualPiece :
    SetLike.GradedSMul (grade R Qᵒᵖ) (pointDualPiece (R := R) (Q := Q) d ℳ) where
  smul_mem {n i} x φ hx hφ := by
    have hxop := (mem_opGrade_iff R Q).mp (opAlgEquiv_mem_opGrade R Q hx)
    by_cases hni : n + i ≤ d
    · rw [vadd_eq_add, mem_pointDualPiece_of_le hni]; intro p hp m hm; rw [ofPointDual_smul]
      exact (mem_pointDualPiece_of_le (by omega)).mp hφ (n + p) (by omega) _
        (SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ) hxop hm)
    · rw [vadd_eq_add, pointDualPiece_eq_bot_of_gt (by omega), Submodule.mem_bot]
      by_cases hi : i ≤ d
      · apply ofPointDual.injective; ext m; rw [ofPointDual_smul, map_zero, LinearMap.zero_apply]
        induction m using DirectSum.Decomposition.inductionOn ℳ with
        | zero => simp
        | @homogeneous p y =>
          exact (mem_pointDualPiece_of_le hi).mp hφ (n + p) (by omega) _
            (SetLike.GradedSMul.smul_mem (A := grade R Q) (B := ℳ) hxop y.2)
        | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂, add_zero]
      · rw [pointDualPiece_eq_bot_of_gt (by omega) ℳ, Submodule.mem_bot] at hφ; rw [hφ, smul_zero]

/-- **Dual auxiliary quiver weight equality** (`lem.aux_quiv_of_dual`): with `dualTriv ψ`, the
weight of `a.op` at step `d - 1 - k` in `M^\vee` equals `auxWeight ψ k a`. -/
theorem auxWeight_pointDual (ψ : VertexTriv (R := R) (Q := Q) d ℳ)
    (k : Fin d) {s t : Q} (a : s ⟶ t) :
    auxWeight (R := R) (Q := Qᵒᵖ) (ℳ := pointDualPiece (R := R) (Q := Q) d ℳ)
        (dualTriv ψ) ⟨d - 1 - k.val, by omega⟩ a.op = auxWeight ψ k a := by
  let k' : Fin d := ⟨d - 1 - k.val, by omega⟩
  have h1 : (⟨d - k'.succ.val, by omega⟩ : Fin (d + 1)) = k.castSucc :=
    Fin.ext (by dsimp [k']; omega)
  have h2 : (⟨d - k'.castSucc.val, by omega⟩ : Fin (d + 1)) = k.succ :=
    Fin.ext (by dsimp [k']; omega)
  change dualTriv ψ k'.succ (Opposite.op s) ⟨(ofArrow a.op : pathAlgebra R Qᵒᵖ) •
      ((dualTriv ψ k'.castSucc (Opposite.op t)).symm 1 : PointDual R Q M), _⟩ = auxWeight ψ k a
  rw [dualTriv_apply, ofPointDual_ofArrow_smul,
    show ((ψ ⟨d - k'.succ.val, by omega⟩ s).symm 1 : M) = ((ψ k.castSucc s).symm 1 : M) by rw [h1],
    show (dualTriv ψ k'.castSucc (Opposite.op t)).symm 1 =
        (pointDualVertexPieceEquiv (R := R) (Q := Q) d ℳ
          (Nat.le_of_lt_succ k'.castSucc.isLt) t).symm
          (ψ ⟨d - k'.castSucc.val, by omega⟩ t).toLinearMap from
      (dualTriv ψ k'.castSucc (Opposite.op t)).injective (by
        rw [LinearEquiv.apply_symm_apply, dualTriv_apply,
          ofPointDual_pointDualVertexPieceEquiv_symm_of_mem]; simp)]
  let m' : vertexPiece (R := R) (Q := Q) ℳ (d - k'.castSucc.val) t :=
    ⟨(ofArrow a : pathAlgebra R Q) • ((ψ k.castSucc s).symm 1 : M),
      (show d - k'.castSucc.val = k.succ.val by dsimp [k']; omega).symm ▸
        ofArrow_smul_mem_vertexPiece a ((ψ k.castSucc s).symm 1).2⟩
  change ofPointDual _ m'.1 = _
  rw [ofPointDual_pointDualVertexPieceEquiv_symm_of_mem (R := R) (Q := Q) d ℳ
    (Nat.le_of_lt_succ k'.castSucc.isLt) t (ψ ⟨d - k'.castSucc.val, by omega⟩ t).toLinearMap m']
  exact (by rintro _ _ rfl _ _ _; rfl : ∀ (i₁ i₂ : Fin (d + 1)) (_ : i₁ = i₂) (x : M) (h₁ h₂),
    ψ i₁ t ⟨x, h₁⟩ = ψ i₂ t ⟨x, h₂⟩) ⟨d - k'.castSucc.val, by omega⟩ k.succ h2 m'.1 _ _

/-- Vertex equivalence between `ModuleAuxQuiver (dualTriv ψ)` and `(ModuleAuxQuiver ψ)ᵒᵖ`. -/
def moduleAuxQuiverDualVertexEquiv (ψ : VertexTriv (R := R) (Q := Q) d ℳ) :
    ModuleAuxQuiver (R := R) (Q := Qᵒᵖ) (ℳ := pointDualPiece (R := R) (Q := Q) d ℳ)
        (dualTriv ψ) ≃ (ModuleAuxQuiver ψ)ᵒᵖ where
  toFun u := Opposite.op ⟨auxVertex ⟨d - u.toAux.level.val, by omega⟩ u.toAux.vertex.unop⟩
  invFun v :=
    ⟨auxVertex ⟨d - v.unop.toAux.level.val, by omega⟩ (Opposite.op v.unop.toAux.vertex)⟩
  left_inv u := ModuleAuxQuiver.ext <| AuxiliaryQuiver.ext
    (Fin.ext (by simp only [auxVertex_level]; have := u.toAux.level.isLt; omega))
    (by simp only [auxVertex_vertex, Opposite.op_unop])
  right_inv v := Opposite.unop_injective <| ModuleAuxQuiver.ext <| AuxiliaryQuiver.ext
    (Fin.ext (by simp only [auxVertex_level]; have := v.unop.toAux.level.isLt; omega))
    (by simp only [auxVertex_vertex, Opposite.unop_op])

/-- Arrow equivalence witnessing `Q_{M^\vee} ≅ (Q_M)ᵒᵖ` (`lem.aux_quiv_of_dual`). -/
def moduleAuxQuiverDualArrowEquiv (ψ : VertexTriv (R := R) (Q := Q) d ℳ)
    (u v : ModuleAuxQuiver (R := R) (Q := Qᵒᵖ) (ℳ := pointDualPiece (R := R) (Q := Q) d ℳ)
      (dualTriv ψ)) :
    (u ⟶ v) ≃ (moduleAuxQuiverDualVertexEquiv ψ u ⟶ moduleAuxQuiverDualVertexEquiv ψ v) where
  toFun e := Opposite.op ⟨(⟨by
      have : u.toAux.level.val + 1 = v.toAux.level.val := e.1.1.down; have := v.toAux.level.isLt
      change (d - v.toAux.level.val) + 1 = d - u.toAux.level.val; omega⟩, e.1.2.unop), by
    have : u.toAux.level.val + 1 = v.toAux.level.val := e.1.1.down; have := v.toAux.level.isLt
    have hidx : (⟨d - 1 - (d - v.toAux.level.val), by omega⟩ : Fin d) =
        ⟨u.toAux.level.val, by omega⟩ := Fin.ext (by dsimp; omega)
    exact auxWeight_pointDual ψ ⟨d - v.toAux.level.val, by omega⟩ e.1.2.unop ▸ hidx ▸ e.2⟩
  invFun e := ⟨(⟨by
      have : (d - v.toAux.level.val) + 1 = d - u.toAux.level.val := by
        simpa [moduleAuxQuiverDualVertexEquiv] using e.unop.1.1.down
      have := u.toAux.level.isLt; have := v.toAux.level.isLt
      change u.toAux.level.val + 1 = v.toAux.level.val; omega⟩, e.unop.1.2.op), by
    have : (d - v.toAux.level.val) + 1 = d - u.toAux.level.val := by
      simpa [moduleAuxQuiverDualVertexEquiv] using e.unop.1.1.down
    have := u.toAux.level.isLt; have := v.toAux.level.isLt
    have hidx : (⟨d - 1 - (d - v.toAux.level.val), by omega⟩ : Fin d) =
        ⟨u.toAux.level.val, by omega⟩ := Fin.ext (by dsimp; omega)
    change auxWeight (dualTriv ψ) ⟨u.toAux.level.val, _⟩ e.unop.1.2.op ≠ 0
    rw [← hidx, auxWeight_pointDual ψ ⟨d - v.toAux.level.val, by omega⟩ e.unop.1.2]; exact e.unop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end WeightedAuxQuiver


end TauCeti.PathAlgebra
