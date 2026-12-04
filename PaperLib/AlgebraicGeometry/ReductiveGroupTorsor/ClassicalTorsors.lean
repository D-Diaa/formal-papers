module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.CohomologicalInvariant.ReductiveComparison
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.ConstantGroup
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.PrimeClosure
public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.QuasiAlgClosed
public import PaperLib.LinearAlgebra.Alternating.BaseChange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.RingTheory.Norm.Units

import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Etale.Field
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.RingTheory.Etale.Torsor.Basic
import TauCeti.RingTheory.Norm.Complex
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Classical Group Torsors, Cyclic Norm-Residue Cohomology, and Char-$p$ Obstruction

Concrete algebraic models of the pointed torsor cohomology functors for $\mathrm{GL}_n$,
$\mathrm{SL}_n$, $\mathbb{G}_m$, and $\mathrm{PGL}_n$ over a base field `F`: Wedderburn's norm
criterion, $C_1$- and separably closed vanishing, real and char-$p$ witnesses, Grothendieck's
prime-splitting theorem, Hilbert 90 for $\mathrm{GL}_n$/$\mathrm{SL}_n$, surjectivity of
`regRepGL2TorsorMorphism`, and the char-$p$ smooth-reduction obstruction for $\mathrm{PGL}_p$.

## Main declarations

- **Cyclic norm-residue ($\mathrm{PGL}_n$)**: `AlgebraicGeometry.CyclicNormResidueRel`,
  `AlgebraicGeometry.cyclicNormResidueRel_iff`, `AlgebraicGeometry.CyclicNormResidue`,
  `AlgebraicGeometry.CyclicNormResidue.mk`, `AlgebraicGeometry.CyclicNormResidue.mk_eq_one_iff`,
  `AlgebraicGeometry.CyclicNormResidue.baseChange`, `AlgebraicGeometry.pglCyclicTorsorFunctor`.
- **Vanishing, witnesses, splitting**:
  `AlgebraicGeometry.pglCyclicTorsorFunctor_eq_triv_of_isC1`,
  `AlgebraicGeometry.pglCyclicTorsorFunctor_eq_triv_of_isSepClosed`,
  `AlgebraicGeometry.exists_ne_triv_pglCyclic_real`,
  `AlgebraicGeometry.exists_isPClosed_ne_triv_bivarPClosure`,
  `AlgebraicGeometry.exists_finite_splitting_dvd_pglCyclic`.
- **Classical groups & obstruction**: `AlgebraicGeometry.VectorSpace`,
  `AlgebraicGeometry.RankedVectorSpace`, `AlgebraicGeometry.VectorSpaceClass`,
  `AlgebraicGeometry.glTorsorFunctor`, `AlgebraicGeometry.glTorsorFunctor_eq_triv`,
  `AlgebraicGeometry.gmTorsorFunctor`, `AlgebraicGeometry.gmTorsorFunctor_eq_triv`,
  `AlgebraicGeometry.VolumeSpace`, `AlgebraicGeometry.FramedVolumeSpace`,
  `AlgebraicGeometry.VolumeSpaceClass`, `AlgebraicGeometry.slTorsorFunctor`,
  `AlgebraicGeometry.slTorsorFunctor_eq_triv`, `AlgebraicGeometry.regRepGL2Hom`,
  `AlgebraicGeometry.regRepGL2Hom_injective`, `AlgebraicGeometry.twoTorsorVectorSpace`,
  `AlgebraicGeometry.regRepGL2TorsorMorphism`,
  `AlgebraicGeometry.regRepGL2TorsorMorphism_app_surjective`,
  `AlgebraicGeometry.projGenLinGroup_map_injective`,
  `AlgebraicGeometry.not_forall_surjective_pglCyclicTorsorFunctor_of_isAlgClosed_of_charP`.
-/

@[expose] public section

open scoped MatrixGroups TensorProduct
open TauCeti.ConstantGroup (coordinateRing)

universe u

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (HopfGaloisTorsor HopfGaloisTorsorEquiv HopfTorsorClass)

/-! ### 1. Cyclic Norm-Residue Cohomology and `pglCyclicTorsorFunctor` -/

private lemma range_normUnits_eq_of_algEquiv {K : Type u} [Field K] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (TauCeti.Algebra.normUnits K : Aˣ →* Kˣ).range =
      (TauCeti.Algebra.normUnits K : Bˣ →* Kˣ).range :=
  Subgroup.ext fun _ ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map e.toMonoidHom u,
        hu ▸ Units.ext (by simp [Algebra.norm_eq_of_algEquiv])⟩,
     fun ⟨v, hv⟩ ↦ ⟨Units.map e.symm.toMonoidHom v,
        hv ▸ Units.ext (by simp [Algebra.norm_eq_of_algEquiv])⟩⟩

private lemma unitsMap_mem_range_normUnits_baseChange {F H K L : Type u} [Field F] [CommRing H]
    [HopfAlgebra F H] [Module.Finite F H] [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (T : HopfGaloisTorsor F H K) {b : Kˣ}
    (hb : b ∈ (TauCeti.Algebra.normUnits K : T.carrierˣ →* Kˣ).range) :
    Units.map σ.toMonoidHom b ∈
      (TauCeti.Algebra.normUnits L : (T.baseChange σ).carrierˣ →* Lˣ).range := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  rw [HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra σ (fun _ ↦ rfl) T]
  let bc := HopfGaloisTorsor.baseChangeOfAlgebra L T
  let e : bc.carrier ≃ₐ[L] L ⊗[K] T.carrier := AlgEquiv.ofRingEquiv
    (f := ⟨⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩) fun _ ↦ rfl
  rw [range_normUnits_eq_of_algEquiv e]
  obtain ⟨u, rfl⟩ := hb
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  have : Module.Free K T.carrier := Module.Free.of_divisionRing K T.carrier
  refine ⟨Units.map Algebra.TensorProduct.includeRight.toMonoidHom u, Units.ext ?_⟩
  rw [TauCeti.Algebra.coe_normUnits, Units.coe_map, Units.coe_map, TauCeti.Algebra.coe_normUnits]
  exact TauCeti.Algebra.norm_baseChange_tmul (A := L) (u : T.carrier)

section CyclicNormResidue

variable {F : Type u} [Field F] {n : ℕ} [NeZero n] {K : Type u} [Field K] [Algebra F K]

/-- Cyclic norm-residue equivalence relation on pairs `(T, b)` of a cyclic `ZMod n`-torsor `T`
over `K` and `b : Kˣ`. -/
def CyclicNormResidueRel
    (p₁ p₂ : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K × Kˣ) : Prop :=
  (p₁.2 ∈ (TauCeti.Algebra.normUnits K : p₁.1.carrierˣ →* Kˣ).range ∧
      p₂.2 ∈ (TauCeti.Algebra.normUnits K : p₂.1.carrierˣ →* Kˣ).range) ∨
    (Nonempty (HopfGaloisTorsorEquiv p₁.1 p₂.1) ∧
      p₁.2 * p₂.2⁻¹ ∈ (TauCeti.Algebra.normUnits K : p₁.1.carrierˣ →* Kˣ).range)

@[simp, grind =]
theorem cyclicNormResidueRel_iff
    {T₁ T₂ : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K} {b₁ b₂ : Kˣ} :
    CyclicNormResidueRel (F := F) (n := n) (K := K) (T₁, b₁) (T₂, b₂) ↔
      (b₁ ∈ (TauCeti.Algebra.normUnits K : T₁.carrierˣ →* Kˣ).range ∧
          b₂ ∈ (TauCeti.Algebra.normUnits K : T₂.carrierˣ →* Kˣ).range) ∨
        (Nonempty (HopfGaloisTorsorEquiv T₁ T₂) ∧
          b₁ * b₂⁻¹ ∈ (TauCeti.Algebra.normUnits K : T₁.carrierˣ →* Kˣ).range) := Iff.rfl

variable (F n K) in
/-- Setoid defining cyclic norm-residue cohomology classes on torsor-unit pairs `(T, b)`. -/
def CyclicNormResidue.setoid :
    Setoid (HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K × Kˣ) where
  r := CyclicNormResidueRel
  iseqv :=
    ⟨fun p ↦ Or.inr ⟨⟨HopfGaloisTorsorEquiv.refl p.1⟩, by rw [mul_inv_cancel]; exact one_mem _⟩,
     by rintro ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ (⟨h₁, h₂⟩ | ⟨⟨e⟩, hmul⟩)
        · exact Or.inl ⟨h₂, h₁⟩
        · refine Or.inr ⟨⟨e.symm⟩, ?_⟩
          rwa [← range_normUnits_eq_of_algEquiv e.toAlgEquiv, ← inv_mem_iff, mul_inv_rev, inv_inv],
     by rintro ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ ⟨T₃, b₃⟩ (⟨h₁, h₂⟩ | ⟨⟨e₁₂⟩, h₁₂⟩) (⟨h₂', h₃⟩ | ⟨⟨e₂₃⟩, hmul⟩)
        · exact Or.inl ⟨h₁, h₃⟩
        · refine Or.inl ⟨h₁, ?_⟩
          rw [← range_normUnits_eq_of_algEquiv e₂₃.toAlgEquiv]
          have h := mul_mem (inv_mem h₂) hmul; rwa [inv_mul_cancel_left, inv_mem_iff] at h
        · refine Or.inl ⟨?_, h₃⟩
          rw [range_normUnits_eq_of_algEquiv e₁₂.toAlgEquiv]
          have h := mul_mem (by rwa [← range_normUnits_eq_of_algEquiv e₁₂.toAlgEquiv]) h₂'
          rwa [inv_mul_cancel_right] at h
        · refine Or.inr ⟨⟨e₁₂.trans e₂₃⟩, ?_⟩
          have h := mul_mem h₁₂ (by rwa [← range_normUnits_eq_of_algEquiv e₁₂.toAlgEquiv] at hmul)
          rwa [mul_assoc, inv_mul_cancel_left] at h⟩

variable (F n K) in
/-- Pointed cyclic norm-residue cohomology set $H^1_{\mathrm{cyc}, n}(K)$ over `K / F`. -/
def CyclicNormResidue : Type (u + 1) := Quotient (CyclicNormResidue.setoid F n K)

namespace CyclicNormResidue

/-- Quotient constructor sending a cyclic torsor `T` and unit `b : Kˣ` to `[(T, b)]`. -/
def mk (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K) (b : Kˣ) :
    CyclicNormResidue F n K := Quotient.mk (setoid F n K) (T, b)

@[simp, grind =]
theorem mk_eq_mk_iff
    {T₁ T₂ : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K} {b₁ b₂ : Kˣ} :
    mk T₁ b₁ = mk T₂ b₂ ↔
      CyclicNormResidueRel (F := F) (n := n) (K := K) (T₁, b₁) (T₂, b₂) := Quotient.eq

/-- Every class in `CyclicNormResidue F n K` is represented by some pair `(T, b)`. -/
theorem exists_rep (x : CyclicNormResidue F n K) :
    ∃ (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K) (b : Kˣ),
      mk T b = x := let ⟨⟨T, b⟩, h⟩ := Quotient.exists_rep x; ⟨T, b, h⟩

/-- Distinguished trivial basepoint `1 := [(trivial, 1)]` in `CyclicNormResidue F n K`. -/
noncomputable instance instOne : One (CyclicNormResidue F n K) where
  one := mk (HopfGaloisTorsor.trivial F (coordinateRing F (Multiplicative (ZMod n))) K) 1

theorem one_def : (1 : CyclicNormResidue F n K) =
    mk (HopfGaloisTorsor.trivial F (coordinateRing F (Multiplicative (ZMod n))) K) 1 := rfl

/-- **Wedderburn's norm criterion**: `[(T, b)] = 1` iff `b` is a norm of a unit of `T`. -/
@[simp, grind =]
theorem mk_eq_one_iff
    {T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K} {b : Kˣ} :
    mk T b = 1 ↔ b ∈ (TauCeti.Algebra.normUnits K : T.carrierˣ →* Kˣ).range := by
  rw [one_def, mk_eq_mk_iff, cyclicNormResidueRel_iff]
  exact ⟨fun h ↦ h.elim And.left fun ⟨_, hb⟩ ↦ by simpa using hb, fun hb ↦ Or.inl ⟨hb, one_mem _⟩⟩

/-- Scalar extension of cyclic norm-residue classes along `σ : K →ₐ[F] L`. -/
noncomputable def baseChange {L : Type u} [Field L] [Algebra F L] (σ : K →ₐ[F] L) :
    CyclicNormResidue F n K → CyclicNormResidue F n L :=
  Quotient.map (fun p ↦ (p.1.baseChange σ, Units.map σ.toMonoidHom p.2)) (by
    rintro ⟨T₁, b₁⟩ ⟨T₂, b₂⟩ (⟨h₁, h₂⟩ | ⟨⟨e⟩, hmul⟩)
    · exact Or.inl ⟨unitsMap_mem_range_normUnits_baseChange σ T₁ h₁,
        unitsMap_mem_range_normUnits_baseChange σ T₂ h₂⟩
    · refine Or.inr ⟨⟨HopfGaloisTorsor.baseChangeCongr σ e⟩, ?_⟩
      rw [← map_inv, ← map_mul]; exact unitsMap_mem_range_normUnits_baseChange σ T₁ hmul)

@[simp, grind =]
theorem baseChange_mk {L : Type u} [Field L] [Algebra F L] (σ : K →ₐ[F] L)
    (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod n))) K) (b : Kˣ) :
    baseChange σ (mk T b) = mk (T.baseChange σ) (Units.map σ.toMonoidHom b) := rfl

@[simp, grind =]
theorem baseChange_one {L : Type u} [Field L] [Algebra F L] (σ : K →ₐ[F] L) :
    baseChange σ (1 : CyclicNormResidue F n K) = 1 := by
  rw [one_def, baseChange_mk, map_one, mk_eq_one_iff]; exact one_mem _

@[simp, grind =]
theorem baseChange_id (x : CyclicNormResidue F n K) : baseChange (AlgHom.id F K) x = x := by
  obtain ⟨T, b, rfl⟩ := exists_rep x; rw [baseChange_mk, mk_eq_mk_iff, cyclicNormResidueRel_iff]
  refine Or.inr ⟨⟨HopfGaloisTorsor.baseChangeIdEquiv T⟩, ?_⟩
  rw [show Units.map (AlgHom.id F K).toMonoidHom b = b from Units.ext rfl, mul_inv_cancel]
  exact one_mem _

/-- Functoriality of `CyclicNormResidue.baseChange` under composition. -/
theorem baseChange_comp {L M : Type u} [Field L] [Algebra F L] [Field M] [Algebra F M]
    (σ : K →ₐ[F] L) (τ : L →ₐ[F] M) (x : CyclicNormResidue F n K) :
    baseChange (τ.comp σ) x = baseChange τ (baseChange σ x) := by
  obtain ⟨T, b, rfl⟩ := exists_rep x
  rw [baseChange_mk, baseChange_mk, baseChange_mk, mk_eq_mk_iff, cyclicNormResidueRel_iff]
  refine Or.inr ⟨⟨HopfGaloisTorsor.baseChangeCompEquiv σ τ T⟩, ?_⟩
  rw [show Units.map (τ.comp σ).toMonoidHom b =
    Units.map τ.toMonoidHom (Units.map σ.toMonoidHom b) from Units.ext rfl, mul_inv_cancel]
  exact one_mem _

end CyclicNormResidue

end CyclicNormResidue

/-- Pointed cyclic norm-residue cohomology functor $K \mapsto H^1_{\mathrm{cyc}, n}(K)$
modeling $H^1(-, \mathrm{PGL}_n)$ via cyclic norm-residue classes. -/
noncomputable def pglCyclicTorsorFunctor (F : Type u) [Field F] (n : ℕ) [NeZero n] :
    PointedFieldFunctor.{u, u + 1} F where
  obj K _ _ := CyclicNormResidue F n K; triv _ _ _ := 1; map σ := CyclicNormResidue.baseChange σ
  map_triv σ := CyclicNormResidue.baseChange_one σ; map_id _ _ _ := CyclicNormResidue.baseChange_id
  map_comp τ σ := CyclicNormResidue.baseChange_comp σ τ

theorem pglCyclicTorsorFunctor_def (F : Type u) [Field F] (n : ℕ) [NeZero n] :
    (pglCyclicTorsorFunctor F n).obj =
      fun K [Field K] [Algebra F K] ↦ CyclicNormResidue F n K := rfl

@[simp, grind =]
theorem pglCyclicTorsorFunctor_obj (F : Type u) [Field F] (n : ℕ) [NeZero n] (K : Type u) [Field K]
    [Algebra F K] : (pglCyclicTorsorFunctor F n).obj K = CyclicNormResidue F n K := rfl

@[simp, grind =]
theorem pglCyclicTorsorFunctor_triv (F : Type u) [Field F] (n : ℕ) [NeZero n] (K : Type u) [Field K]
    [Algebra F K] : (pglCyclicTorsorFunctor F n).triv K = (1 : CyclicNormResidue F n K) := rfl

@[simp, grind =]
theorem pglCyclicTorsorFunctor_map (F : Type u) [Field F] (n : ℕ) [NeZero n]
    {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (x : CyclicNormResidue F n K) :
    (pglCyclicTorsorFunctor F n).map σ x = CyclicNormResidue.baseChange σ x := rfl

/-! ### 2. $C_1$-Vanishing, Nontriviality Witnesses, and Grothendieck Prime-Splitting -/

/-- **Unconditional $C_1$-triviality** for `pglCyclicTorsorFunctor`. -/
theorem pglCyclicTorsorFunctor_eq_triv_of_isC1 {F : Type u} [Field F] {n : ℕ} [NeZero n]
    (K : Type u) [Field K] [Algebra F K] [Field.IsC1 K]
    (x : (pglCyclicTorsorFunctor F n).obj K) : x = (pglCyclicTorsorFunctor F n).triv K := by
  obtain ⟨T, b, rfl⟩ := CyclicNormResidue.exists_rep x
  rw [pglCyclicTorsorFunctor_triv]; change CyclicNormResidue.mk T b = 1
  rw [CyclicNormResidue.mk_eq_one_iff]
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  have : Algebra.Etale K T.carrier := T.isHopfGaloisOver.etale
  have : Nontrivial T.carrier := T.isHopfGaloisOver.nontrivial
  exact Field.IsC1.surjective_normUnits_of_etale (K := K) (A := T.carrier) b

/-- **Separably closed triviality** for `pglCyclicTorsorFunctor`. -/
theorem pglCyclicTorsorFunctor_eq_triv_of_isSepClosed {F : Type u} [Field F] {n : ℕ} [NeZero n]
    (K : Type u) [Field K] [Algebra F K] [IsSepClosed K]
    (x : (pglCyclicTorsorFunctor F n).obj K) : x = (pglCyclicTorsorFunctor F n).triv K := by
  obtain ⟨T, b, rfl⟩ := CyclicNormResidue.exists_rep x
  rw [pglCyclicTorsorFunctor_triv]; change CyclicNormResidue.mk T b = 1
  rw [CyclicNormResidue.mk_eq_one_iff]
  obtain ⟨e⟩ := HopfTorsorClass.mk_eq_one_iff.mp (Subsingleton.elim (HopfTorsorClass.mk T) 1)
  rw [range_normUnits_eq_of_algEquiv e.toAlgEquiv]
  exact TauCeti.ConstantGroup.surjective_normUnits_trivial_torsor b

private noncomputable def coordinateTensorEquiv (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] :
    A ⊗[R] coordinateRing R Γ ≃ₐ[A] (Γ → A) := by
  classical
  let _ := Fintype.ofFinite Γ
  exact (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
      (TauCeti.ConstantGroup.functionAlgEquiv R Γ)).toRingEquiv) (fun a ↦ by simp)).trans
    ((Algebra.TensorProduct.piRight R A A fun _ : Γ ↦ R).trans
      (AlgEquiv.piCongrRight fun _ ↦ Algebra.TensorProduct.rid R A A))

@[simp]
private lemma coordinateTensorEquiv_tmul (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] (a : A) (f : coordinateRing R Γ)
    (g : Γ) : coordinateTensorEquiv R Γ A (a ⊗ₜ[R] f) g =
      a * algebraMap R A (TauCeti.ConstantGroup.functionAlgEquiv R Γ f g) := by
  classical
  let _ := Fintype.ofFinite Γ; dsimp only [coordinateTensorEquiv]
  change Algebra.TensorProduct.rid R A A (Algebra.TensorProduct.piRight R A A (fun _ : Γ ↦ R)
    (a ⊗ₜ[R] TauCeti.ConstantGroup.functionAlgEquiv R Γ f) g) = _
  simp [Algebra.smul_def, mul_comm]

private noncomputable def finiteGaloisTorsor (F K L : Type u) (Γ : Type) [Field F] [Field K]
    [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Group Γ]
    [Finite Γ] [MulSemiringAction Γ L] [SMulCommClass Γ F L] [IsGaloisGroup Γ K L] :
    HopfGaloisTorsor F (coordinateRing F Γ) K := by
  classical
  let _ := Fintype.ofFinite Γ
  let ρ : Representation F Γ L :=
    { toFun g := ⟨⟨fun x ↦ g • x, smul_add g⟩, fun r x ↦ by simp [smul_comm g r x]⟩
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp [mul_smul] }
  let _ : TauCeti.Comodule F (coordinateRing F Γ) L :=
    TauCeti.ConstantGroup.representationComodule F ρ
  have hcoact_eq (x : L) :
      coordinateTensorEquiv F Γ L (TauCeti.Comodule.coact (R := F) (C := coordinateRing F Γ) x) =
        fun g ↦ g • x := by
    ext g; rw [TauCeti.ConstantGroup.representationComodule_coact_apply, map_sum, Finset.sum_apply]
    simp [ρ, TauCeti.ConstantGroup.ofConv_delta_single]
  let _ : TauCeti.ComoduleAlgebra F (coordinateRing F Γ) L :=
    { coact_one := (coordinateTensorEquiv F Γ L).injective
        (by rw [hcoact_eq, map_one]; ext g; simp)
      coact_mul x y := (coordinateTensorEquiv F Γ L).injective
        (by rw [hcoact_eq, map_mul, hcoact_eq, hcoact_eq]; ext g; simp [smul_mul']) }
  have hK (c : K) :
      algebraMap K L c ∈ TauCeti.ComoduleAlgebra.coinvariants F (coordinateRing F Γ) L := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
    apply (coordinateTensorEquiv F Γ L).injective; ext g
    change coordinateTensorEquiv F Γ L
      (TauCeti.Comodule.coact (R := F) (C := coordinateRing F Γ) (algebraMap K L c)) g = _
    rw [hcoact_eq, coordinateTensorEquiv_tmul, map_one, Pi.one_apply, map_one, mul_one]
    simp [smul_algebraMap]
  have hgal : (coordinateTensorEquiv F Γ L).toAlgHom.comp (TauCeti.ComoduleAlgebra.galoisMap K hK) =
      TauCeti.MulSemiringAction.tensorToPi K L Γ := by
    apply Algebra.TensorProduct.ext'; intro a b; ext g
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TauCeti.ComoduleAlgebra.galoisMap_tmul, map_mul, Pi.mul_apply, coordinateTensorEquiv_tmul,
      map_one, Pi.one_apply, mul_one, TauCeti.MulSemiringAction.tensorToPi_tmul]
    rw [hcoact_eq]
  exact { carrier := L, isHopfGaloisOver := ⟨inferInstance, hK,
    (EquivLike.comp_bijective _ (coordinateTensorEquiv F Γ L)).mp
      ((congrArg Function.Bijective (congrArg DFunLike.coe hgal)).mpr
        (TauCeti.Algebra.IsFiniteEtaleTorsor.iff_isGaloisGroup.mpr
          inferInstance).bijective_tensorToPi)⟩ }

/-- **Hamilton quaternion nontriviality witness**: for every subfield `F ⊆ ℝ`, `ℝ` is `2`-closed
and `[(ℂ/ℝ, -1)] ≠ 1` in `(pglCyclicTorsorFunctor F 2).obj ℝ`. -/
theorem exists_ne_triv_pglCyclic_real (F : Type) [Field F] [Algebra F ℝ] :
    Field.IsPClosed 2 ℝ ∧
      ∃ x : (pglCyclicTorsorFunctor F 2).obj ℝ, x ≠ (pglCyclicTorsorFunctor F 2).triv ℝ := by
  let _ : Algebra F ℂ := ((algebraMap ℝ ℂ).comp (algebraMap F ℝ)).toAlgebra
  have _ : IsScalarTower F ℝ ℂ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois ℝ ℂ := Algebra.IsQuadraticExtension.isGalois ℝ ℂ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Multiplicative (ZMod 2) ≃* Gal(ℂ/ℝ) := mulEquivOfPrimeCardEq (p := 2)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    ((IsGalois.card_aut_eq_finrank ℝ ℂ).trans Complex.finrank_real_complex)
  let _ : MulSemiringAction (Multiplicative (ZMod 2)) ℂ := MulSemiringAction.compHom ℂ e.toMonoidHom
  have _ : SMulCommClass (Multiplicative (ZMod 2)) ℝ ℂ := ⟨fun g c z ↦ by
    change (e g) (c • z) = c • (e g) z
    rw [Algebra.smul_def, map_mul, (e g).commutes, Algebra.smul_def]⟩
  have _ : SMulCommClass (Multiplicative (ZMod 2)) F ℂ := ⟨fun g c z ↦ by
    rw [← IsScalarTower.algebraMap_smul ℝ c z, smul_comm, IsScalarTower.algebraMap_smul]⟩
  have _ : IsGaloisGroup (Multiplicative (ZMod 2)) ℝ ℂ := IsGaloisGroup.of_mulEquiv e fun _ _ ↦ rfl
  let T := finiteGaloisTorsor F ℝ ℂ (Multiplicative (ZMod 2))
  refine ⟨Real.isPClosed_two, CyclicNormResidue.mk T (-1 : ℝˣ), fun h ↦ ?_⟩
  rw [pglCyclicTorsorFunctor_triv] at h; change CyclicNormResidue.mk T (-1 : ℝˣ) = 1 at h
  rw [CyclicNormResidue.mk_eq_one_iff] at h; dsimp only [T, finiteGaloisTorsor] at h
  have hmem := (TauCeti.mem_normGroup_iff_exists_normUnits (K := ℝ) (L := ℂ)).mpr h
  rw [TauCeti.normGroup_real_complex, Units.mem_posSubgroup] at hmem; norm_num at hmem

/-- **Characteristic-$p$ bivariate $p$-closure nontriviality witness**: for every field `F` of
prime characteristic `p`, `Field.BivarPClosure F p` is $p$-closed and
`(pglCyclicTorsorFunctor F p).obj (Field.BivarPClosure F p)` is nontrivial. -/
theorem exists_isPClosed_ne_triv_bivarPClosure (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] :
    Field.IsPClosed p (Field.BivarPClosure F p) ∧
      ∃ x : (pglCyclicTorsorFunctor F p).obj (Field.BivarPClosure F p),
        x ≠ (pglCyclicTorsorFunctor F p).triv (Field.BivarPClosure F p) := by
  obtain ⟨L, _, _, _, _, _, _, _, u, hu⟩ :=
    Field.BivarPClosure.exists_cyclic_galois_notMem_range_normUnits F p
  let T := finiteGaloisTorsor F (Field.BivarPClosure F p) L (Multiplicative (ZMod p))
  refine ⟨Field.BivarPClosure.isPClosed F p, CyclicNormResidue.mk T u, fun h ↦ ?_⟩
  rw [pglCyclicTorsorFunctor_triv] at h; change CyclicNormResidue.mk T u = 1 at h
  rw [CyclicNormResidue.mk_eq_one_iff] at h; dsimp only [T, finiteGaloisTorsor] at h; exact hu h

private lemma quot_finrank_dvd_torsor_finrank {F K : Type u} [Field F] {q : ℕ} [NeZero q]
    [Field K] [Algebra F K]
    (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod q))) K)
    (m : Ideal T.carrier) [m.IsMaximal] :
    Module.finrank K (T.carrier ⧸ m) ∣ Module.finrank K T.carrier := by
  classical
  let Γ := Multiplicative (ZMod q); let A := T.carrier
  have : Nontrivial A := T.isHopfGaloisOver.nontrivial
  have : Module.Finite K A := T.isHopfGaloisOver.finite
  have hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let evalAct (g : Γ) : A →ₐ[K] A :=
    (((Pi.evalAlgHom A (fun _ ↦ A) g).comp (coordinateTensorEquiv F Γ A).toAlgHom).restrictScalars
        K).comp (TauCeti.ComoduleAlgebra.coactAlgHomOver K hK)
  have hevalAct_eq (g : Γ) (a : A) : evalAct g a = coordinateTensorEquiv F Γ A
      (TauCeti.Comodule.coact (R := F) (C := coordinateRing F Γ) a) g := by
    simp [evalAct, TauCeti.ComoduleAlgebra.coactAlgHomOver_apply]
  have hevalAct_base (g : Γ) (a : A) : evalAct g a = TauCeti.Comodule.basePointsRepresentation
      (R := F) (H := coordinateRing F Γ) A (TauCeti.ConstantGroup.toPoints F Γ g) a := by
    have hlid := congrArg (TensorProduct.lid F A)
      (TauCeti.Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation (R := F)
        (H := coordinateRing F Γ) (M := A) (TauCeti.ConstantGroup.toPoints F Γ g) a)
    simp only [TensorProduct.lid_tmul, one_smul] at hlid; rw [← hlid, hevalAct_eq]
    induction TauCeti.Comodule.coact (R := F) (C := coordinateRing F Γ) a
      using TensorProduct.inductionOn with
    | tmul x f => simp [coordinateTensorEquiv_tmul, Algebra.smul_def, mul_comm]
    | add u v hu hv => simp [hu, hv]
  let actHom : Γ →* (A →ₐ[K] A) :=
    { toFun := evalAct, map_one' := by ext a; rw [hevalAct_base, map_one, map_one]; rfl
      map_mul' g h := by
        ext a; rw [hevalAct_base, map_mul, map_mul]
        exact (hevalAct_base g _).symm.trans (congrArg (evalAct g) (hevalAct_base h a).symm) }
  let _ : MulSemiringAction Γ A :=
    { smul g a := actHom g a, one_smul a := by change actHom 1 a = a; rw [map_one]; rfl
      mul_smul g h a := by change actHom (g * h) a = _; rw [map_mul]; rfl
      smul_zero g := map_zero (actHom g), smul_add g := map_add (actHom g),
      smul_one g := map_one (actHom g), smul_mul g := map_mul (actHom g) }
  have _ : SMulCommClass Γ K A := ⟨fun g c a ↦ by
    change actHom g (c • a) = c • actHom g a
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.smul_def]⟩
  have hgal : (coordinateTensorEquiv F Γ A).toAlgHom.comp (TauCeti.ComoduleAlgebra.galoisMap K hK) =
      TauCeti.MulSemiringAction.tensorToPi K A Γ := by
    apply Algebra.TensorProduct.ext'; intro a b; ext g; simp [← hevalAct_eq]; rfl
  have het : TauCeti.Algebra.IsFiniteEtaleTorsor Γ K A := ⟨T.isHopfGaloisOver.etale, inferInstance,
    inferInstance, by rw [← hgal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
                      exact (coordinateTensorEquiv F Γ A).bijective.comp
                        T.isHopfGaloisOver.bijective_galoisMap⟩
  obtain ⟨_, hinv, _⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp het
  let mg (g : Γ) : Ideal A := Ideal.comap (actHom g).toRingHom m
  have hinf_bot : (⨅ g : Γ, mg g) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Ideal.mem_bot]
    obtain ⟨u, hu⟩ := het.bijective_tensorToPi.2 (Pi.single 1 1)
    obtain ⟨S, rfl⟩ := TensorProduct.exists_finset u
    have hS (g : Γ) : ∑ p ∈ S, p.1 * (g • p.2) = (Pi.single 1 1 : Γ → A) g := by
      simpa using congr_fun hu g
    have hsum_zero (y : A) : ∑ g : Γ, g • (y * x) = 0 := by
      obtain ⟨c, hc⟩ := hinv.isInvariant _ (TauCeti.smul_sum_smul (G := Γ) · (y * x))
      have hcm : algebraMap K A c ∈ m := hc ▸ m.sum_mem fun g _ ↦ by
        have hg : actHom g x ∈ m := Ideal.mem_iInf.mp hx g
        change actHom g (y * x) ∈ m; rw [map_mul]; exact m.mul_mem_left _ hg
      by_contra hne
      exact Ideal.IsMaximal.ne_top inferInstance (m.eq_top_of_isUnit_mem hcm
        ((algebraMap K A).isUnit_map (show c ≠ 0 from fun h0 ↦
          hne (by rw [← hc, h0, map_zero])).isUnit))
    have hsum_id := (RingHom.id A).sum_mul_sum_smul (MonoidHom.id Γ) (fun _ _ ↦ rfl) hS x
    simp only [RingHom.id_apply, MonoidHom.id_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, one_smul, hsum_zero, mul_zero, Finset.sum_const_zero] at hsum_id
    exact hsum_id.symm
  let ι : Finset (Ideal A) := Finset.univ.image mg
  have hι_max (J : ι) : J.1.IsMaximal := let ⟨g, _, hg⟩ := Finset.mem_image.mp J.2
    hg ▸ Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv Γ A g).surjective
  have hι_inf : (⨅ J : ι, J.1) = ⊥ := le_antisymm (hinf_bot ▸ le_iInf fun g ↦
    iInf_le (fun J : ι ↦ J.1) ⟨mg g, Finset.mem_image_of_mem mg (Finset.mem_univ g)⟩) bot_le
  have hpair : Pairwise fun J₁ J₂ : ι ↦ IsCoprime J₁.1 J₂.1 := fun J₁ J₂ hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hι_max J₁) (hι_max J₂) fun h ↦ hne (Subtype.ext h))
  let qPiAlg : A ≃ₐ[K] ∀ J : ι, A ⧸ J.1 := (AlgEquiv.quotientBot K A).symm.trans
    ((Ideal.quotientEquivAlgOfEq K hι_inf.symm).trans (AlgEquiv.ofRingEquiv
      (f := Ideal.quotientInfRingEquivPiQuotient (fun J : ι ↦ J.1) hpair) fun _ ↦ by ext _; rfl))
  have hfactor (J : ι) : Module.finrank K (A ⧸ J.1) = Module.finrank K (A ⧸ m) := by
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp J.2
    let eG : A ≃ₐ[K] A :=
      AlgEquiv.ofBijective (actHom g) (MulSemiringAction.toRingEquiv Γ A g).bijective
    exact LinearEquiv.finrank_eq (Ideal.quotientEquivAlg J.1 m eG
      (by rw [← hg]; exact (Ideal.map_comap_of_surjective _ eG.surjective m).symm)).toLinearEquiv
  have hfin : Module.finrank K A = Fintype.card ι * Module.finrank K (A ⧸ m) := by
    rw [LinearEquiv.finrank_eq qPiAlg.toLinearEquiv, Module.finrank_pi_fintype]; simp [hfactor]
  exact ⟨Fintype.card ι, by rw [hfin, mul_comm]⟩

private lemma finrank_constantGroup_torsor {F K : Type u} [Field F] {Γ : Type} [Group Γ]
    [Finite Γ] [Field K] [Algebra F K] (T : HopfGaloisTorsor F (coordinateRing F Γ) K) :
    Module.finrank K T.carrier = Nat.card Γ := by
  classical
  let _ := Fintype.ofFinite Γ
  rw [T.isHopfGaloisOver.finrank_eq,
    LinearEquiv.finrank_eq (TauCeti.ConstantGroup.functionAlgEquiv F Γ).toLinearEquiv,
    Module.finrank_pi, Nat.card_eq_fintype_card]

/-- **Grothendieck's prime-splitting property** for `pglCyclicTorsorFunctor`: for prime `q`, every
class in `(pglCyclicTorsorFunctor F q).obj K` splits over a finite extension `L / K` with
`[L : K] ∣ q`. -/
theorem exists_finite_splitting_dvd_pglCyclic {F : Type u} [Field F] (q : ℕ) [Fact q.Prime]
    (K : Type u) [Field K] [Algebra F K] (x : (pglCyclicTorsorFunctor F q).obj K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower F K L),
      Module.Finite K L ∧ Module.finrank K L ∣ q ∧
        (pglCyclicTorsorFunctor F q).map (IsScalarTower.toAlgHom F K L) x =
          (pglCyclicTorsorFunctor F q).triv L := by
  classical
  obtain ⟨T, b, rfl⟩ := CyclicNormResidue.exists_rep x
  have : Nontrivial T.carrier := T.isHopfGaloisOver.nontrivial
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T.carrier
  let L := T.carrier ⧸ m; let _ : Field L := Ideal.Quotient.field m
  have hfinL : Module.Finite K L :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap Ideal.Quotient.mk_surjective
  have hfinT : Module.finrank K T.carrier = q := by
    rw [finrank_constantGroup_torsor T, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinL,
    by simpa [hfinT] using quot_finrank_dvd_torsor_finrank T m, ?_⟩
  rw [pglCyclicTorsorFunctor_map, CyclicNormResidue.baseChange_mk, pglCyclicTorsorFunctor_triv]
  change CyclicNormResidue.mk _ _ = 1
  rw [CyclicNormResidue.mk_eq_one_iff, HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra
    (IsScalarTower.toAlgHom F K L) (fun _ ↦ rfl) T]
  let T_bc := HopfGaloisTorsor.baseChangeOfAlgebra L T
  let ε : T_bc.carrier →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) (Ideal.Quotient.mkₐ K m) fun _ _ ↦ Commute.all _ _
  obtain ⟨e⟩ := (HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom T_bc).mpr ⟨ε⟩
  rw [range_normUnits_eq_of_algEquiv e.toAlgEquiv]
  exact TauCeti.ConstantGroup.surjective_normUnits_trivial_torsor _

/-! ### 3. Classical Special Groups ($\mathrm{GL}_n$, $\mathrm{SL}_n$, $\mathbb{G}_m$),
$\mathrm{PGL}_n$, and Char-$p$ Obstruction -/

/-- Bundled `K`-vector space in `Type u`. -/
structure VectorSpace (K : Type u) [Field K] : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- `K`-module structure on `carrier`. -/
  [module : Module K carrier]

attribute [instance] VectorSpace.addCommGroup VectorSpace.module

/-- Finite-dimensional `K`-vector space of exact dimension `n`. -/
def RankedVectorSpace (K : Type u) [Field K] (n : ℕ) : Type (u + 1) :=
  { V : VectorSpace K // Module.Finite K V.carrier ∧ Module.finrank K V.carrier = n }

/-- Standard coordinate `n`-space `Fin n → K` as a `RankedVectorSpace K n`. -/
noncomputable def RankedVectorSpace.standard (K : Type u) [Field K] (n : ℕ) :
    RankedVectorSpace K n :=
  let b := Pi.basisFun K (Fin n)
  ⟨{ carrier := Fin n → K }, Module.Finite.of_basis b,
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩

/-- Linear isomorphism setoid on `RankedVectorSpace K n`. -/
def VectorSpaceClass.setoid (K : Type u) [Field K] (n : ℕ) : Setoid (RankedVectorSpace K n) where
  r V₁ V₂ := Nonempty (V₁.1.carrier ≃ₗ[K] V₂.1.carrier)
  iseqv := ⟨fun V ↦ ⟨.refl K V.1.carrier⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Pointed set $\mathcal{V}_n(K)$ of `K`-linear isomorphism classes of `n`-spaces. -/
def VectorSpaceClass (K : Type u) [Field K] (n : ℕ) : Type (u + 1) :=
  Quotient (VectorSpaceClass.setoid K n)

namespace VectorSpaceClass

/-- Quotient constructor sending an `n`-dimensional `K`-vector space to its class `[V]`. -/
def mk {K : Type u} [Field K] {n : ℕ} (V : RankedVectorSpace K n) : VectorSpaceClass K n :=
  Quotient.mk (setoid K n) V

@[simp, grind =]
theorem mk_eq_mk_iff {K : Type u} [Field K] {n : ℕ} {V₁ V₂ : RankedVectorSpace K n} :
    mk V₁ = mk V₂ ↔ Nonempty (V₁.1.carrier ≃ₗ[K] V₂.1.carrier) := Quotient.eq

/-- Every class in `VectorSpaceClass K n` is represented by some `RankedVectorSpace K n`. -/
theorem exists_rep {K : Type u} [Field K] {n : ℕ} (x : VectorSpaceClass K n) :
    ∃ V : RankedVectorSpace K n, mk V = x := Quotient.exists_rep x

/-- Distinguished basepoint `[K^n]` in `VectorSpaceClass K n`. -/
noncomputable instance instOne (K : Type u) [Field K] (n : ℕ) : One (VectorSpaceClass K n) where
  one := mk (RankedVectorSpace.standard K n)

theorem one_def (K : Type u) [Field K] (n : ℕ) :
    (1 : VectorSpaceClass K n) = mk (RankedVectorSpace.standard K n) := rfl

/-- **Hilbert's Theorem 90 for $\mathrm{GL}_n$**: `VectorSpaceClass K n` is a subsingleton. -/
instance instSubsingleton (K : Type u) [Field K] (n : ℕ) : Subsingleton (VectorSpaceClass K n) := by
  have htriv (x : VectorSpaceClass K n) : x = 1 := by
    obtain ⟨V, rfl⟩ := exists_rep x; have : Module.Finite K V.1.carrier := V.2.1
    have : Module.Free K V.1.carrier := Module.Free.of_divisionRing K V.1.carrier
    rw [one_def, mk_eq_mk_iff]; dsimp only [RankedVectorSpace.standard]
    exact ⟨(Module.finBasisOfFinrankEq K V.1.carrier V.2.2).equivFun⟩
  exact ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩

/-- Scalar extension of `n`-dimensional `K`-vector space classes along `σ : K →ₐ[F] L`. -/
noncomputable def baseChange {F K L : Type u} [Field F] [Field K] [Algebra F K] [Field L]
    [Algebra F L] {n : ℕ} (σ : K →ₐ[F] L) : VectorSpaceClass K n → VectorSpaceClass L n :=
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  Quotient.map (fun V ↦ have : Module.Finite K V.1.carrier := V.2.1
      have : Module.Free K V.1.carrier := Module.Free.of_divisionRing K V.1.carrier
      ⟨{ carrier := L ⊗[K] V.1.carrier }, inferInstance, Module.finrank_baseChange.trans V.2.2⟩)
    (fun _ _ h ↦ h.elim fun e ↦ ⟨e.baseChange K L _ _⟩)

end VectorSpaceClass

/-- Pointed torsor cohomology functor $K \mapsto \mathcal{V}_n(K)$ for $\mathrm{GL}_n$. -/
noncomputable def glTorsorFunctor (F : Type u) [Field F] (n : ℕ) :
    PointedFieldFunctor.{u, u + 1} F where
  obj K _ _ := VectorSpaceClass K n; triv _ _ _ := 1; map σ := VectorSpaceClass.baseChange σ
  map_triv _ := Subsingleton.elim _ _; map_id _ _ _ _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

@[simp, grind =]
theorem glTorsorFunctor_obj (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K] :
    (glTorsorFunctor F n).obj K = VectorSpaceClass K n := rfl

@[simp, grind =]
theorem glTorsorFunctor_triv (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K] :
    (glTorsorFunctor F n).triv K = (1 : VectorSpaceClass K n) := rfl

/-- **Hilbert's Theorem 90 for $\mathrm{GL}_n$**. -/
theorem glTorsorFunctor_eq_triv (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K]
    (x : (glTorsorFunctor F n).obj K) : x = (glTorsorFunctor F n).triv K :=
  Subsingleton.elim (α := VectorSpaceClass K n) x 1

/-- Pointed torsor cohomology functor for $\mathbb{G}_m$, defined as `glTorsorFunctor F 1`. -/
noncomputable def gmTorsorFunctor (F : Type u) [Field F] : PointedFieldFunctor.{u, u + 1} F :=
  glTorsorFunctor F 1

theorem gmTorsorFunctor_def (F : Type u) [Field F] : gmTorsorFunctor F = glTorsorFunctor F 1 := rfl

/-- **Hilbert's Theorem 90 for $\mathbb{G}_m$**. -/
theorem gmTorsorFunctor_eq_triv (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K]
    (x : (gmTorsorFunctor F).obj K) : x = (gmTorsorFunctor F).triv K :=
  glTorsorFunctor_eq_triv F 1 K x

/-- Bundled `K`-vector space equipped with an alternating `n`-form (volume form). -/
structure VolumeSpace (K : Type u) [Field K] (n : ℕ) extends VectorSpace K where
  /-- Alternating `n`-multilinear volume form `carrier^n → K`. -/
  volume : carrier [⋀^Fin n]→ₗ[K] K

/-- Volume-framed `n`-dimensional `K`-vector space `(V, ω)` with `ω = b.det`. -/
def FramedVolumeSpace (K : Type u) [Field K] (n : ℕ) : Type (u + 1) :=
  { V : VolumeSpace K n // ∃ b : Module.Basis (Fin n) K V.carrier, V.volume = b.det }

/-- Standard volume-framed coordinate space `(Fin n → K, (Pi.basisFun K (Fin n)).det)`. -/
noncomputable def FramedVolumeSpace.standard (K : Type u) [Field K] (n : ℕ) :
    FramedVolumeSpace K n :=
  ⟨{ carrier := Fin n → K, volume := (Pi.basisFun K (Fin n)).det }, Pi.basisFun K (Fin n), rfl⟩

/-- Volume-preserving linear isomorphism setoid on `FramedVolumeSpace K n`. -/
def VolumeSpaceClass.setoid (K : Type u) [Field K] (n : ℕ) : Setoid (FramedVolumeSpace K n) where
  r V₁ V₂ := Nonempty
    { φ : V₁.1.carrier ≃ₗ[K] V₂.1.carrier // V₂.1.volume.compLinearMap φ.toLinearMap = V₁.1.volume }
  iseqv := ⟨fun V ↦ ⟨⟨.refl K V.1.carrier, by ext v; rfl⟩⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨⟨φ.symm, by ext v; simp [← hφ]⟩⟩,
    fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨⟨φ₁.trans φ₂, by ext v; simp [← h₂, ← h₁]⟩⟩⟩

/-- Pointed set $\mathcal{V}^{\mathrm{vol}}_n(K)$ of volume-framed `n`-space classes. -/
def VolumeSpaceClass (K : Type u) [Field K] (n : ℕ) : Type (u + 1) :=
  Quotient (VolumeSpaceClass.setoid K n)

namespace VolumeSpaceClass

/-- Quotient constructor sending a volume-framed `n`-space to its class `[(V, ω)]`. -/
def mk {K : Type u} [Field K] {n : ℕ} (V : FramedVolumeSpace K n) : VolumeSpaceClass K n :=
  Quotient.mk (setoid K n) V

@[simp, grind =]
theorem mk_eq_mk_iff {K : Type u} [Field K] {n : ℕ} {V₁ V₂ : FramedVolumeSpace K n} :
    mk V₁ = mk V₂ ↔ Nonempty { φ : V₁.1.carrier ≃ₗ[K] V₂.1.carrier //
      V₂.1.volume.compLinearMap φ.toLinearMap = V₁.1.volume } := Quotient.eq

/-- Every class in `VolumeSpaceClass K n` is represented by some `FramedVolumeSpace K n`. -/
theorem exists_rep {K : Type u} [Field K] {n : ℕ} (x : VolumeSpaceClass K n) :
    ∃ V : FramedVolumeSpace K n, mk V = x := Quotient.exists_rep x

/-- Distinguished basepoint `[(K^n, det)]` in `VolumeSpaceClass K n`. -/
noncomputable instance instOne (K : Type u) [Field K] (n : ℕ) : One (VolumeSpaceClass K n) where
  one := mk (FramedVolumeSpace.standard K n)

theorem one_def (K : Type u) [Field K] (n : ℕ) :
    (1 : VolumeSpaceClass K n) = mk (FramedVolumeSpace.standard K n) := rfl

/-- **Hilbert's Theorem 90 for $\mathrm{SL}_n$**: `VolumeSpaceClass K n` is a subsingleton. -/
instance instSubsingleton (K : Type u) [Field K] (n : ℕ) : Subsingleton (VolumeSpaceClass K n) := by
  have htriv (x : VolumeSpaceClass K n) : x = 1 := by
    obtain ⟨V, rfl⟩ := exists_rep x; obtain ⟨b, hb⟩ := V.2
    rw [one_def, mk_eq_mk_iff]; refine ⟨⟨b.equivFun, ?_⟩⟩
    let F := (Pi.basisFun K (Fin n)).det.compLinearMap b.equivFun.toLinearMap
    have hFb : F b = 1 := by
      have heq : (fun i ↦ b.equivFun (b i)) = (Pi.basisFun K (Fin n) : Fin n → Fin n → K) := by
        ext i j; simp [Pi.single_apply, eq_comm]
      change (Pi.basisFun K (Fin n)).det (fun i ↦ b.equivFun (b i)) = 1
      rw [heq, Module.Basis.det_self]
    change F = V.1.volume; rw [F.eq_smul_basis_det b, hFb, one_smul, hb]
  exact ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩

/-- Scalar extension of volume-framed `n`-space classes along `σ : K →ₐ[F] L`. -/
noncomputable def baseChange {F K L : Type u} [Field F] [Field K] [Algebra F K] [Field L]
    [Algebra F L] {n : ℕ} (σ : K →ₐ[F] L) : VolumeSpaceClass K n → VolumeSpaceClass L n :=
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  Quotient.map
    (fun V ↦ ⟨{ carrier := L ⊗[K] V.1.carrier
                volume := AlternatingMap.liftBaseChange L
                  ((Algebra.linearMap K L).compAlternatingMap V.1.volume) },
       let ⟨b, hb⟩ := V.2; ⟨b.baseChange L,
         by rw [hb, AlternatingMap.liftBaseChange_algebraMap_compAlternatingMap_det]⟩⟩)
    (fun _ _ h ↦ h.elim fun ⟨φ, hφ⟩ ↦ ⟨⟨φ.baseChange K L _ _, AlternatingMap.ext_tmul_one fun v ↦ by
      simp only [AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe,
        LinearEquiv.baseChange_tmul, AlternatingMap.liftBaseChange_one_tmul,
        LinearMap.compAlternatingMap_apply, Algebra.linearMap_apply]
      exact congrArg (algebraMap K L) (congrArg (fun f ↦ f v) hφ)⟩⟩)

end VolumeSpaceClass

/-- Pointed torsor cohomology functor $K \mapsto \mathcal{V}^{\mathrm{vol}}_n(K)$ for
$\mathrm{SL}_n$. -/
noncomputable def slTorsorFunctor (F : Type u) [Field F] (n : ℕ) :
    PointedFieldFunctor.{u, u + 1} F where
  obj K _ _ := VolumeSpaceClass K n; triv _ _ _ := 1; map σ := VolumeSpaceClass.baseChange σ
  map_triv _ := Subsingleton.elim _ _; map_id _ _ _ _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

@[simp, grind =]
theorem slTorsorFunctor_obj (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K] :
    (slTorsorFunctor F n).obj K = VolumeSpaceClass K n := rfl

@[simp, grind =]
theorem slTorsorFunctor_triv (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K] :
    (slTorsorFunctor F n).triv K = (1 : VolumeSpaceClass K n) := rfl

/-- **Hilbert's Theorem 90 for $\mathrm{SL}_n$**. -/
theorem slTorsorFunctor_eq_triv (F : Type u) [Field F] (n : ℕ) (K : Type u) [Field K] [Algebra F K]
    (x : (slTorsorFunctor F n).obj K) : x = (slTorsorFunctor F n).triv K :=
  Subsingleton.elim (α := VolumeSpaceClass K n) x 1

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl

/-- Regular-representation group homomorphism `Multiplicative (ZMod 2) →* GL(2, K)` sending the
non-trivial element to the swap permutation matrix. -/
def regRepGL2Hom (K : Type*) [CommRing K] :
    Multiplicative (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 2) K :=
  let sw : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  have hsw : sw * sw = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sw, Matrix.mul_apply, Fin.sum_univ_two]
  { toFun g := if g.toAdd = 0 then 1 else ⟨sw, sw, hsw, hsw⟩
    map_one' := by simp
    map_mul' g h := by
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmodTwo_eq_zero_or_one g.toAdd with hg | hg <;>
        rcases zmodTwo_eq_zero_or_one h.toAdd with hh | hh <;>
        simp [toAdd_mul, hg, hh, h10, h11, Units.ext_iff, hsw] }

/-- On every nontrivial ring `K`, `regRepGL2Hom K` is injective. -/
theorem regRepGL2Hom_injective (K : Type*) [CommRing K] [Nontrivial K] :
    Function.Injective (regRepGL2Hom K) := by
  intro g₁ g₂ h
  have h01 := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 0 1) h
  rcases zmodTwo_eq_zero_or_one g₁.toAdd with h₁ | h₁ <;>
    rcases zmodTwo_eq_zero_or_one g₂.toAdd with h₂ | h₂
  · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)
  · have hg₁ : g₁ = 1 := Multiplicative.toAdd.injective h₁
    have hg₂ : g₂ ≠ 1 := fun e ↦ by simp [e] at h₂
    simp [regRepGL2Hom, hg₁, hg₂] at h01
  · have hg₁ : g₁ ≠ 1 := fun e ↦ by simp [e] at h₁
    have hg₂ : g₂ = 1 := Multiplicative.toAdd.injective h₂
    simp [regRepGL2Hom, hg₁, hg₂] at h01
  · exact Multiplicative.toAdd.injective (h₁.trans h₂.symm)

/-- Underlying `2`-dimensional `K`-vector space of a `ZMod 2`-Hopf–Galois torsor over `K`. -/
noncomputable def twoTorsorVectorSpace {F K : Type u} [Field F] [Field K] [Algebra F K]
    (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod 2))) K) :
    RankedVectorSpace K 2 :=
  have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
  ⟨{ carrier := T.carrier }, inferInstance, by
    rw [finrank_constantGroup_torsor T, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩

/-- Regular-representation torsor morphism
`hopfTorsorFunctor F (coordinateRing F (Multiplicative (ZMod 2))) → glTorsorFunctor F 2`. -/
noncomputable def regRepGL2TorsorMorphism (F : Type u) [Field F] :
    TorsorFunctorMorphism (hopfTorsorFunctor F (coordinateRing F (Multiplicative (ZMod 2))))
      (glTorsorFunctor F 2) where
  app _ _ _ α := VectorSpaceClass.mk (twoTorsorVectorSpace (Classical.choose α.exists_rep))
  map_triv K _ _ := Subsingleton.elim (α := VectorSpaceClass K 2) _ 1
  naturality {_ L} _ _ _ _ _ _ := Subsingleton.elim (α := VectorSpaceClass L 2) _ _

@[simp, grind =]
theorem regRepGL2TorsorMorphism_app_mk (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K]
    (T : HopfGaloisTorsor F (coordinateRing F (Multiplicative (ZMod 2))) K) :
    (regRepGL2TorsorMorphism F).app K (HopfTorsorClass.mk T) =
      VectorSpaceClass.mk (twoTorsorVectorSpace T) :=
  Subsingleton.elim (α := VectorSpaceClass K 2) _ _

/-- Every component of `regRepGL2TorsorMorphism F` is surjective. -/
theorem regRepGL2TorsorMorphism_app_surjective (F : Type u) [Field F] (K : Type u) [Field K]
    [Algebra F K] : Function.Surjective ((regRepGL2TorsorMorphism F).app K) := fun y ↦
  ⟨(hopfTorsorFunctor F _).triv K, Subsingleton.elim (α := VectorSpaceClass K 2) _ y⟩

/-- **Faithfulness of projective linear points**: for any `n ≥ 1` and `ι : K →+* L`,
`Matrix.ProjGenLinGroup.map ι : PGL(n, K) →* PGL(n, L)` is injective. -/
theorem projGenLinGroup_map_injective {K L : Type*} [Field K] [Field L] {n : ℕ} [NeZero n]
    (ι : K →+* L) : Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin n) ι) := by
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
  obtain ⟨u, hu⟩ := hg
  have h00 : ι ((A : Matrix (Fin n) (Fin n) K) 0 0) = (u : L) := by
    simpa [Matrix.GeneralLinearGroup.map_apply] using (congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin n) L ↦ (M : Matrix (Fin n) (Fin n) L) 0 0) hu).symm
  have hk0 : (A : Matrix (Fin n) (Fin n) K) 0 0 ≠ 0 :=
    fun h0 ↦ u.ne_zero (by rw [h0, map_zero] at h00; exact h00.symm)
  let k : Kˣ := Units.mk0 ((A : Matrix (Fin n) (Fin n) K) 0 0) hk0
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨k, Units.ext (Matrix.ext fun i j ↦ ι.injective ?_)⟩
  have hij := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin n) L ↦ (M : Matrix (Fin n) (Fin n) L) i j) hu
  change _ = ι ((A : Matrix (Fin n) (Fin n) K) i j) at hij
  rw [← hij]; by_cases heq : i = j <;> simp [heq, h00, k]

/-- **Unconditional characteristic-$p$ smooth-reduction obstruction**: over any algebraically
closed field `F` of prime characteristic `p`, no torsor morphism
`φ : H^1_{fppf}(-, (ℤ/pℤ)_F) → pglCyclicTorsorFunctor F p` is surjective on every field extension
`K / F`. -/
theorem not_forall_surjective_pglCyclicTorsorFunctor_of_isAlgClosed_of_charP
    (F : Type u) [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ¬ ∃ φ : TorsorFunctorMorphism
        (hopfTorsorFunctor F (coordinateRing F (Multiplicative (ZMod p))))
        (pglCyclicTorsorFunctor F p),
        ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K) := by
  rintro ⟨φ, hsurj⟩; let K := Field.BivarPClosure F p
  obtain ⟨_, x, hx⟩ := exists_isPClosed_ne_triv_bivarPClosure F p; obtain ⟨η, rfl⟩ := hsurj K x
  obtain ⟨K₀, hdesc, htr⟩ := TauCeti.ConstantGroup.exists_descendsTo_trdeg_le_one_of_charP p η
  obtain ⟨η₀, rfl⟩ := (HopfTorsorClass.descendsTo_iff η K₀).mp hdesc
  have : Field.IsC1 K₀ := Field.IsC1.of_trdeg_le_one htr
  have htriv : φ.app K₀ η₀ = (pglCyclicTorsorFunctor F p).triv K₀ :=
    pglCyclicTorsorFunctor_eq_triv_of_isC1 K₀ (φ.app K₀ η₀)
  have hnat : φ.app K ((hopfTorsorFunctor F _).map K₀.val η₀) =
      (pglCyclicTorsorFunctor F p).triv K := by
    rw [φ.naturality K₀.val η₀, htriv, PointedFieldFunctor.map_triv]
  exact hx hnat

end AlgebraicGeometry
