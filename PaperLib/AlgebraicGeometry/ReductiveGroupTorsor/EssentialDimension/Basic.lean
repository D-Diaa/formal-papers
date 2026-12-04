module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.GaloisDescent
public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.SetTheory.Cardinal.ENat

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Hom
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars

/-!
# Essential Dimension and Essential $p$-Dimension: Foundations and Base-Field Monotonicity

Develops the canonical definitions and foundational API of essential dimension
(`AlgebraicGeometry.HopfTorsorClass.essentialDim`, `HopfAlgebra.essentialDim`) and essential
$p$-dimension (`HopfAlgebra.essentialDimAt`) for affine group schemes represented by commutative
Hopf algebras over a field $F$, valued in `ℕ∞` (`ENat`), together with bialgebra-isomorphism
invariance and base-field monotonicity.

## Main declarations

- `AlgebraicGeometry.HopfTorsorClass.descendsTo_top`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_def`,
  `AlgebraicGeometry.HopfTorsorClass.exists_descendsTo_essentialDim`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_le_of_descendsTo`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_le_trdeg`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_le_iff`,
  `AlgebraicGeometry.HopfTorsorClass.le_essentialDim_iff`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_one`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_eq_zero_iff`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_le_of_baseChange`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_baseChange_eq_of_algEquiv`:
  essential dimension of a Hopf–Galois torsor class and its descent, triviality, and base-change
  properties.
- `HopfAlgebra.essentialDim`, `HopfAlgebra.essentialDim_def`,
  `HopfAlgebra.essentialDimAt`, `HopfAlgebra.essentialDimAt_def`,
  `HopfAlgebra.essentialDim_le_iff`, `HopfAlgebra.essentialDimAt_le_iff`,
  `HopfAlgebra.essentialDim_le_essentialDim`, `HopfAlgebra.essentialDim_le_essentialDimAt`,
  `HopfAlgebra.essentialDimAt_le_essentialDim`, `HopfAlgebra.essentialDim_self`,
  `HopfAlgebra.essentialDimAt_self`:
  essential dimension and essential $p$-dimension of affine group schemes $\mathrm{Spec}\,H$.
- `HopfAlgebra.essentialDim_eq_of_bialgEquiv`, `HopfAlgebra.essentialDimAt_eq_of_bialgEquiv`,
  `HopfAlgebra.essentialDim_baseChange_le`, `HopfAlgebra.essentialDimAt_baseChange_le`,
  `HopfAlgebra.essentialDim_coordinateRing_le`, `HopfAlgebra.essentialDimAt_coordinateRing_le`:
  bialgebra-isomorphism invariance and base-field monotonicity.
-/

public section

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin Cardinal PaperLib.HopfAlgebra
open TauCeti
open PaperLib.HopfAlgebra (IsSmoothFinite)
open PaperLib.AlgebraicGeometry (HopfGaloisTorsorEquiv)

universe u

/-! ### 1. Canonical definitions and basic API -/

namespace AlgebraicGeometry.HopfTorsorClass

section EssentialDim

variable {F H K L : Type u} [Field F] [CommRing H] [HopfAlgebra F H]
  [Field K] [Algebra F K] [Field L] [Algebra F L]

/-- Every torsor class over `K` descends to `⊤ : IntermediateField F K`. -/
theorem descendsTo_top (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) : α.DescendsTo ⊤ := by
  refine (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff α ⊤).mpr
    ⟨α.baseChange (IntermediateField.topEquiv.symm.toAlgHom), ?_⟩
  rw [← PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp,
    show (⊤ : IntermediateField F K).val.comp
      (IntermediateField.topEquiv (F := F) (E := K)).symm.toAlgHom = AlgHom.id F K from
      AlgHom.ext fun _ ↦ rfl, PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_id]

/-- The **essential dimension** $\mathrm{ed}_F(\alpha) \in \mathbb{N}\cup\{\infty\}$ of a
Hopf–Galois torsor class $\alpha \in H^1(K, \mathrm{Spec}\,H)$ over $F$. -/
noncomputable def essentialDim (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ K₀ : IntermediateField F K, α.DescendsTo K₀ ∧ (Algebra.trdeg F K₀).toENat = d}

/-- Definitional unfolding of `HopfTorsorClass.essentialDim`. -/
theorem essentialDim_def (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    essentialDim α = sInf {d : ℕ∞ | ∃ K₀ : IntermediateField F K,
      α.DescendsTo K₀ ∧ (Algebra.trdeg F K₀).toENat = d} := by rfl

/-- The infimum defining `HopfTorsorClass.essentialDim` is attained by some subfield $K_0$. -/
theorem exists_descendsTo_essentialDim (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    ∃ K₀ : IntermediateField F K,
      α.DescendsTo K₀ ∧ (Algebra.trdeg F K₀).toENat = essentialDim α :=
  csInf_mem (s := {d : ℕ∞ | ∃ K₀ : IntermediateField F K,
      α.DescendsTo K₀ ∧ (Algebra.trdeg F K₀).toENat = d})
    ⟨(Algebra.trdeg F (⊤ : IntermediateField F K)).toENat, ⊤, descendsTo_top α, rfl⟩

/-- If $\alpha$ descends to $K_0 \subseteq K$, then
$\mathrm{ed}_F(\alpha) \le \mathrm{trdeg}_F K_0$. -/
theorem essentialDim_le_of_descendsTo {α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K}
    {K₀ : IntermediateField F K}
    (h : α.DescendsTo K₀) : essentialDim α ≤ (Algebra.trdeg F K₀).toENat :=
  sInf_le ⟨K₀, h, rfl⟩

/-- The essential dimension of a torsor class over $K$ is at most $\mathrm{trdeg}_F(K)$. -/
theorem essentialDim_le_trdeg (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    essentialDim α ≤ (Algebra.trdeg F K).toENat := by
  simpa only [AlgEquiv.trdeg_eq (IntermediateField.topEquiv (F := F) (E := K))] using
    essentialDim_le_of_descendsTo (descendsTo_top α)

/-- Upper-bound characterization of `HopfTorsorClass.essentialDim`. -/
theorem essentialDim_le_iff {α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K} {d : ℕ∞} :
    essentialDim α ≤ d ↔
      ∃ K₀ : IntermediateField F K, α.DescendsTo K₀ ∧ (Algebra.trdeg F K₀).toENat ≤ d :=
  ⟨fun h ↦ let ⟨K₀, hd, ht⟩ := exists_descendsTo_essentialDim α; ⟨K₀, hd, ht.le.trans h⟩,
   fun ⟨_, hd, hle⟩ ↦ (essentialDim_le_of_descendsTo hd).trans hle⟩

/-- Lower-bound characterization of `HopfTorsorClass.essentialDim`. -/
theorem le_essentialDim_iff {α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K} {d : ℕ∞} :
    d ≤ essentialDim α ↔
      ∀ K₀ : IntermediateField F K, α.DescendsTo K₀ → d ≤ (Algebra.trdeg F K₀).toENat := by
  rw [essentialDim_def, le_sInf_iff]
  exact ⟨fun h K₀ hd ↦ h _ ⟨K₀, hd, rfl⟩, fun h _ ⟨K₀, hd, ht⟩ ↦ ht ▸ h K₀ hd⟩

/-- The trivial torsor class `1` has essential dimension `0`. -/
@[simp, grind =]
theorem essentialDim_one : essentialDim (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) =
    0 := by
  rw [← nonpos_iff_eq_zero]
  calc essentialDim (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K)
      ≤ (Algebra.trdeg F (⊥ : IntermediateField F K)).toENat :=
        essentialDim_le_of_descendsTo
          ((PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
            ⟨1, PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_one _⟩)
    _ = 0 := by rw [AlgEquiv.trdeg_eq (IntermediateField.botEquiv F K), trdeg_eq_zero, map_zero]

/-- A torsor class has essential dimension `0` iff it descends to an algebraic subfield. -/
theorem essentialDim_eq_zero_iff {α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K} :
    essentialDim α = 0 ↔
      ∃ K₀ : IntermediateField F K, α.DescendsTo K₀ ∧ Algebra.IsAlgebraic F K₀ := by
  rw [← nonpos_iff_eq_zero, essentialDim_le_iff]
  refine exists_congr fun K₀ ↦ and_congr_right fun _ ↦ ?_
  rw [← Nat.cast_zero, Cardinal.toENat_le_natCast, Nat.cast_zero, nonpos_iff_eq_zero,
    trdeg_eq_zero_iff]

/-- Essential dimension does not increase along any $F$-embedding `σ : K →ₐ[F] L`. -/
theorem essentialDim_le_of_baseChange (σ : K →ₐ[F] L)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    essentialDim (α.baseChange σ) ≤ essentialDim α := by
  obtain ⟨K₀, hdesc, htr⟩ := exists_descendsTo_essentialDim α
  obtain ⟨α₀, rfl⟩ := (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  let K₁ := K₀.map σ; let e : K₀ ≃ₐ[F] K₁ := K₀.equivMap σ
  have hdesc₁ : ((α₀.baseChange K₀.val).baseChange σ).DescendsTo K₁ :=
    (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr ⟨α₀.baseChange e.toAlgHom,
      by
      rw [← PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp,
        show K₁.val.comp e.toAlgHom =
          σ.comp K₀.val from AlgHom.ext fun _ ↦ rfl,
            PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp]⟩
  calc essentialDim ((α₀.baseChange K₀.val).baseChange σ)
      ≤ (Algebra.trdeg F K₁).toENat := essentialDim_le_of_descendsTo hdesc₁
    _ = (Algebra.trdeg F K₀).toENat := by rw [AlgEquiv.trdeg_eq e]
    _ = essentialDim (α₀.baseChange K₀.val) := htr

/-- Essential dimension is invariant under $F$-algebra isomorphisms of the base field. -/
theorem essentialDim_baseChange_eq_of_algEquiv (e : K ≃ₐ[F] L)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    essentialDim (α.baseChange e.toAlgHom) = essentialDim α := by
  refine le_antisymm (essentialDim_le_of_baseChange e.toAlgHom α) ?_
  have hback := essentialDim_le_of_baseChange e.symm.toAlgHom (α.baseChange e.toAlgHom)
  rwa [← PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp, AlgEquiv.symm_comp,
    PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_id] at hback

end EssentialDim

end AlgebraicGeometry.HopfTorsorClass

namespace HopfAlgebra

section EssentialDimDefs

variable (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H]

/-- The **essential dimension** $\mathrm{ed}_F(\mathrm{Spec}\,H) \in \mathbb{N}\cup\{\infty\}$ of
an affine group scheme $\mathrm{Spec}\,H$ over a field $F$. -/
noncomputable def essentialDim : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K),
    AlgebraicGeometry.HopfTorsorClass.essentialDim α = d}

/-- Definitional unfolding of `HopfAlgebra.essentialDim`. -/
theorem essentialDim_def :
    essentialDim F H = sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K)
      (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K),
      AlgebraicGeometry.HopfTorsorClass.essentialDim α = d} := by rfl

/-- The **essential $p$-dimension** $\mathrm{ed}_F(\mathrm{Spec}\,H; p)$ of an affine group
scheme $\mathrm{Spec}\,H$ over a field $F$ at $p \in \mathbb{N}$. -/
noncomputable def essentialDimAt (p : ℕ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), Field.IsPClosed p K ∧
    ∃ α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K,
      AlgebraicGeometry.HopfTorsorClass.essentialDim α = d}

/-- Definitional unfolding of `HopfAlgebra.essentialDimAt`. -/
theorem essentialDimAt_def (p : ℕ) :
    essentialDimAt F H p = sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Field.IsPClosed p K ∧ ∃ α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K,
        AlgebraicGeometry.HopfTorsorClass.essentialDim α = d} := by rfl

variable {F H}

/-- Upper-bound characterization of `HopfAlgebra.essentialDim`. -/
theorem essentialDim_le_iff {d : ℕ∞} :
    essentialDim F H ≤ d ↔
      ∀ (K : Type u) [Field K] [Algebra F K]
        (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K),
        AlgebraicGeometry.HopfTorsorClass.essentialDim α ≤ d := by
  rw [essentialDim_def, sSup_le_iff]
  exact ⟨fun h K _ _ α ↦ h _ ⟨K, inferInstance, inferInstance, α, rfl⟩,
    fun h _ ⟨K, _, _, α, hα⟩ ↦ hα ▸ h K α⟩

/-- Upper-bound characterization of `HopfAlgebra.essentialDimAt`. -/
theorem essentialDimAt_le_iff {p : ℕ} {d : ℕ∞} :
    essentialDimAt F H p ≤ d ↔
      ∀ (K : Type u) [Field K] [Algebra F K], Field.IsPClosed p K →
        ∀ α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K,
          AlgebraicGeometry.HopfTorsorClass.essentialDim α ≤ d := by
  rw [essentialDimAt_def, sSup_le_iff]
  exact ⟨fun h K _ _ hK α ↦ h _ ⟨K, inferInstance, inferInstance, hK, α, rfl⟩,
    fun h _ ⟨K, _, _, hK, α, hα⟩ ↦ hα ▸ h K hK α⟩

/-- Every torsor class over $K/F$ has essential dimension at most `HopfAlgebra.essentialDim F H`. -/
theorem essentialDim_le_essentialDim {K : Type u} [Field K] [Algebra F K]
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    AlgebraicGeometry.HopfTorsorClass.essentialDim α ≤ essentialDim F H :=
  le_sSup ⟨K, inferInstance, inferInstance, α, rfl⟩

/-- Every torsor class over a $p$-closed extension $K/F$ has essential dimension at most
`HopfAlgebra.essentialDimAt F H p`. -/
theorem essentialDim_le_essentialDimAt {K : Type u} [Field K] [Algebra F K] {p : ℕ}
    (hK : Field.IsPClosed p K) (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K) :
    AlgebraicGeometry.HopfTorsorClass.essentialDim α ≤ essentialDimAt F H p :=
  le_sSup ⟨K, inferInstance, inferInstance, hK, α, rfl⟩

end EssentialDimDefs

/-- Essential $p$-dimension never exceeds essential dimension. -/
theorem essentialDimAt_le_essentialDim (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    (p : ℕ) : essentialDimAt F H p ≤ essentialDim F H :=
  essentialDimAt_le_iff.mpr fun _ _ _ _ α ↦ essentialDim_le_essentialDim α

/-- The trivial group scheme $\mathrm{Spec}\,F$ has essential dimension `0`. -/
@[simp, grind =]
theorem essentialDim_self (F : Type u) [Field F] : essentialDim F F = 0 := by
  rw [← nonpos_iff_eq_zero, essentialDim_le_iff]; intro K _ _ α
  have : IsSmoothFinite F F := ⟨⟩
  have hcard : Nat.card (SepClosedPoints F F K) = 1 := by
    rw [natCard_sepClosedPoints_eq_finrank, Module.finrank_self]
  have : Subsingleton (SepClosedPoints F F K) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have : Subsingleton (NonabelianH1 (AbsoluteGaloisGroup K) (SepClosedPoints F F K)) :=
    ⟨fun x y ↦ by
      induction x using NonabelianH1.induction_on with | mk f =>
      induction y using NonabelianH1.induction_on with | mk g =>
      congr 1; exact NonabelianH1.Cocycle.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Subsingleton (PaperLib.AlgebraicGeometry.HopfTorsorClass F F K) :=
    (AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1 F F K).injective.subsingleton
  rw [Subsingleton.elim α 1, AlgebraicGeometry.HopfTorsorClass.essentialDim_one]

/-- The trivial group scheme $\mathrm{Spec}\,F$ has essential $p$-dimension `0` for every $p$. -/
@[simp, grind =]
theorem essentialDimAt_self (F : Type u) [Field F] (p : ℕ) : essentialDimAt F F p = 0 :=
  nonpos_iff_eq_zero.mp <| (essentialDimAt_le_essentialDim F F p).trans (essentialDim_self F).le

end HopfAlgebra

/-! ### 2. Bialgebra isomorphism invariance and base-field monotonicity -/

namespace AlgebraicGeometry

section BialgEquivTransport

variable {F H₁ H₂ K L : Type u} [Field F]
  [CommRing H₁] [HopfAlgebra F H₁] [CommRing H₂] [HopfAlgebra F H₂]
  [Field K] [Algebra F K] [Field L] [Algebra F L]

private noncomputable def torsorMapBialgEquiv (e : H₁ ≃ₐc[F] H₂)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K)
      : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₂ K :=
  let _ : ComoduleAlgebra F H₂ T.carrier := ComoduleAlgebra.Corestrict e.toBialgHom
  have hK (c : K) : algebraMap K T.carrier c ∈ ComoduleAlgebra.coinvariants F H₂ T.carrier := by
    rw [ComoduleAlgebra.mem_coinvariants, ComoduleAlgebra.corestrict_coact_apply,
      ComoduleAlgebra.mem_coinvariants.mp (T.isHopfGaloisOver.algebraMap_mem_coinvariants c),
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom, map_one]
  let eTens : T.carrier ⊗[F] H₁ ≃ₐ[T.carrier] T.carrier ⊗[F] H₂ :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr
      (AlgEquiv.refl : T.carrier ≃ₐ[F] T.carrier) e.toAlgEquiv).toRingEquiv) (fun a ↦ by
        change Algebra.TensorProduct.map (AlgHom.id F T.carrier) e.toAlgEquiv.toAlgHom
          (a ⊗ₜ[F] 1) = a ⊗ₜ[F] 1; simp)
  have hgal : ComoduleAlgebra.galoisMap (R := F) (H := H₂) K hK =
      eTens.toAlgHom.comp (ComoduleAlgebra.galoisMap (R := F) (H := H₁) K
        T.isHopfGaloisOver.algebraMap_mem_coinvariants) := by
    apply Algebra.TensorProduct.ext'; intro a b
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ComoduleAlgebra.galoisMap_tmul,
      ComoduleAlgebra.galoisMap_tmul, map_mul, ComoduleAlgebra.corestrict_coact_apply,
      show eTens (a ⊗ₜ[F] 1) = a ⊗ₜ[F] 1 by
        change Algebra.TensorProduct.map (AlgHom.id F T.carrier) e.toAlgEquiv.toAlgHom
          (a ⊗ₜ[F] 1) = a ⊗ₜ[F] 1; simp]; rfl
  { carrier := T.carrier
    isHopfGaloisOver := ⟨T.isHopfGaloisOver.faithfullyFlat, hK, by
      rw [hgal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact eTens.bijective.comp T.isHopfGaloisOver.bijective_galoisMap⟩ }

private lemma torsorMapBialgEquiv_coact (e : H₁ ≃ₐc[F] H₂)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K)
    (x : T.carrier) :
    Comodule.coact (R := F) (C := H₂) (M := (torsorMapBialgEquiv e T).carrier) x =
      Algebra.TensorProduct.map (AlgHom.id F T.carrier) e.toBialgHom.toAlgHom
        (Comodule.coact (R := F) (C := H₁) x) :=
  ComoduleAlgebra.corestrict_coact_apply e.toBialgHom x

private noncomputable def torsorEquivMapBialgEquiv (e : H₁ ≃ₐc[F] H₂)
    {T₁ T₂ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K} (φ : HopfGaloisTorsorEquiv T₁ T₂) :
    HopfGaloisTorsorEquiv (torsorMapBialgEquiv e T₁) (torsorMapBialgEquiv e T₂) := by
  dsimp only [torsorMapBialgEquiv]
  refine { toAlgEquiv := φ.toAlgEquiv, map_coact' := fun x ↦ ?_ }
  rw [ComoduleAlgebra.corestrict_coact_apply, ComoduleAlgebra.corestrict_coact_apply,
    φ.map_coact, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp,
    AlgHom.comp_id]

private noncomputable def torsorMapBialgEquivBaseChange (e : H₁ ≃ₐc[F] H₂) (σ : K →ₐ[F] L)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K) :
    HopfGaloisTorsorEquiv ((torsorMapBialgEquiv e T).baseChange σ)
      (torsorMapBialgEquiv e (T.baseChange σ)) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  rw [PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra σ (fun _ ↦ rfl),
    PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra σ (fun _ ↦ rfl)]
  let T' := torsorMapBialgEquiv e T; let TL := T.baseChangeOfAlgebra L
  have hco (z : L ⊗[K] T.carrier) :
      Algebra.TensorProduct.map (AlgHom.id F (L ⊗[K] T.carrier)) e.toBialgHom.toAlgHom
        (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants z) =
      ComoduleAlgebra.baseChangeCoact L T'.isHopfGaloisOver.algebraMap_mem_coinvariants z := by
    induction z using TensorProduct.inductionOn with
    | tmul l a =>
      have h1 := ComoduleAlgebra.baseChangeCoact_tmul (B' := L)
        T.isHopfGaloisOver.algebraMap_mem_coinvariants l a
      have h2 := ComoduleAlgebra.baseChangeCoact_tmul (B' := L)
        T'.isHopfGaloisOver.algebraMap_mem_coinvariants l a
      refine (congrArg _ h1).trans (Eq.trans ?_ h2.symm)
      rw [torsorMapBialgEquiv_coact e T a]
      induction Comodule.coact (R := F) (C := H₁) a using TensorProduct.inductionOn with
      | tmul x h =>
        simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, BialgHom.coe_toAlgHom]
        exact (Algebra.TensorProduct.assoc_symm_tmul (R := F) (S := K) (T := L)
          (A := L) (C := T'.carrier) (D := H₂) l x (e h)).symm
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add, hu, hv]
        exact ((congrArg (Algebra.TensorProduct.assoc F K L L T'.carrier H₂).symm
          (TensorProduct.tmul_add (R := K) l _ _)).trans (map_add _ _ _)).symm
    | add x y hx hy =>
      have h2 := map_add (ComoduleAlgebra.baseChangeCoact L
        T'.isHopfGaloisOver.algebraMap_mem_coinvariants) x y
      exact (congrArg _ (map_add _ _ _)).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans h2.symm))
  refine { toAlgEquiv := AlgEquiv.refl, map_coact' := fun z ↦ ?_ }
  have hL : Comodule.coact (R := F) (C := H₂) (M := (torsorMapBialgEquiv e TL).carrier) z =
      Algebra.TensorProduct.map (AlgHom.id F (L ⊗[K] T.carrier)) e.toBialgHom.toAlgHom
        (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants z) :=
    (torsorMapBialgEquiv_coact e TL z).trans
      (congrArg _ (ComoduleAlgebra.coact_baseChange (B' := L)
        T.isHopfGaloisOver.algebraMap_mem_coinvariants z))
  have hR : Algebra.TensorProduct.map
        ((AlgEquiv.refl : (T'.baseChangeOfAlgebra L).carrier ≃ₐ[L]
          (torsorMapBialgEquiv e TL).carrier).toAlgHom.restrictScalars F) (AlgHom.id F H₂)
        (Comodule.coact (R := F) (C := H₂) (M := (T'.baseChangeOfAlgebra L).carrier) z) =
      ComoduleAlgebra.baseChangeCoact L T'.isHopfGaloisOver.algebraMap_mem_coinvariants z := by
    have hbc := ComoduleAlgebra.coact_baseChange (B' := L)
      T'.isHopfGaloisOver.algebraMap_mem_coinvariants z
    have hid (w : L ⊗[K] T.carrier ⊗[F] H₂) :
        Algebra.TensorProduct.map (AlgHom.id F (L ⊗[K] T.carrier)) (AlgHom.id F H₂) w = w := by
      rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]
    exact (congrArg _ hbc).trans (hid _)
  exact hL.trans ((hco z).trans hR.symm)

private theorem torsorMapBialgEquiv_symm_comp (e : H₁ ≃ₐc[F] H₂)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K) :
    PaperLib.AlgebraicGeometry.HopfTorsorClass.mk
        (torsorMapBialgEquiv e.symm (torsorMapBialgEquiv e T)) =
      PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T :=
  PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff.mpr ⟨{
    toAlgEquiv := AlgEquiv.refl
    map_coact' := fun x ↦ by
      rw [torsorMapBialgEquiv_coact e.symm (torsorMapBialgEquiv e T) x,
        torsorMapBialgEquiv_coact e T x]
      change Comodule.coact (R := F) (C := H₁) (M := T.carrier) x =
        Algebra.TensorProduct.map (AlgHom.id F T.carrier) (AlgHom.id F H₁)
          (Algebra.TensorProduct.map (AlgHom.id F T.carrier) e.symm.toBialgHom.toAlgHom
            (Algebra.TensorProduct.map (AlgHom.id F T.carrier) e.toBialgHom.toAlgHom
              (Comodule.coact (R := F) (C := H₁) (M := T.carrier) x)))
      rw [Algebra.TensorProduct.map_id, AlgHom.id_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
        show e.symm.toBialgHom.toAlgHom.comp e.toBialgHom.toAlgHom = AlgHom.id F H₁ from
          AlgHom.ext fun h ↦ e.symm_apply_apply h,
        Algebra.TensorProduct.map_id, AlgHom.id_apply] }⟩

private theorem essentialDim_mapBialgEquiv_le (e : H₁ ≃ₐc[F] H₂)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H₁ K) :
    HopfTorsorClass.essentialDim
        (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk (torsorMapBialgEquiv e T)) ≤
      HopfTorsorClass.essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T) := by
  obtain ⟨K₀, hdesc, htr⟩ :=
    HopfTorsorClass.exists_descendsTo_essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T)
  obtain ⟨α₀, hα₀⟩ := (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  obtain ⟨T₀, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α₀
  have hdesc₂ :
      (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk (torsorMapBialgEquiv e T)).DescendsTo K₀ := by
    refine (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
      ⟨PaperLib.AlgebraicGeometry.HopfTorsorClass.mk (torsorMapBialgEquiv e T₀), ?_⟩
    rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_mk,
      PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff] at hα₀ ⊢
    exact hα₀.elim fun φ ↦ ⟨(torsorMapBialgEquivBaseChange e K₀.val T₀).trans
      (torsorEquivMapBialgEquiv e φ)⟩
  exact (HopfTorsorClass.essentialDim_le_of_descendsTo hdesc₂).trans htr.le

end BialgEquivTransport

end AlgebraicGeometry

namespace HopfAlgebra

section BialgEquivInvariance

variable {F H₁ H₂ : Type u} [Field F] [CommRing H₁] [HopfAlgebra F H₁]
  [CommRing H₂] [HopfAlgebra F H₂]

private theorem essentialDim_le_of_bialgEquiv (e : H₁ ≃ₐc[F] H₂) :
    essentialDim F H₁ ≤ essentialDim F H₂ := by
  rw [essentialDim_le_iff]; intro K _ _ α
  obtain ⟨T, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α
  rw [← AlgebraicGeometry.torsorMapBialgEquiv_symm_comp e T]
  exact (AlgebraicGeometry.essentialDim_mapBialgEquiv_le e.symm _).trans
    (essentialDim_le_essentialDim _)

/-- Essential dimension is invariant under $F$-bialgebra isomorphism. -/
theorem essentialDim_eq_of_bialgEquiv (e : H₁ ≃ₐc[F] H₂) :
    essentialDim F H₁ = essentialDim F H₂ :=
  le_antisymm (essentialDim_le_of_bialgEquiv e) (essentialDim_le_of_bialgEquiv e.symm)

private theorem essentialDimAt_le_of_bialgEquiv (e : H₁ ≃ₐc[F] H₂) (p : ℕ) :
    essentialDimAt F H₁ p ≤ essentialDimAt F H₂ p := by
  rw [essentialDimAt_le_iff]; intro K _ _ hK α
  obtain ⟨T, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α
  rw [← AlgebraicGeometry.torsorMapBialgEquiv_symm_comp e T]
  exact (AlgebraicGeometry.essentialDim_mapBialgEquiv_le e.symm _).trans
    (essentialDim_le_essentialDimAt hK _)

/-- Essential $p$-dimension is invariant under $F$-bialgebra isomorphism. -/
theorem essentialDimAt_eq_of_bialgEquiv (e : H₁ ≃ₐc[F] H₂) (p : ℕ) :
    essentialDimAt F H₁ p = essentialDimAt F H₂ p :=
  le_antisymm (essentialDimAt_le_of_bialgEquiv e p) (essentialDimAt_le_of_bialgEquiv e.symm p)

end BialgEquivInvariance

end HopfAlgebra

namespace AlgebraicGeometry

section BaseFieldRestriction

variable {F H E K L : Type u} [Field F] [CommRing H] [HopfAlgebra F H]
  [Field E] [Algebra F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

private lemma cancelBaseChange_lin_eq_alg {A : Type u} [CommRing A] [Algebra F A] [Algebra E A]
    [IsScalarTower F E A] (z : A ⊗[E] (E ⊗[F] H)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange F E E A H z =
      Algebra.TensorProduct.cancelBaseChange F E E A H z := by
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | tmul e h => simp | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp [map_add, hu, hv]

private lemma cancelBaseChange_carrier_eq {A : Type u} [CommRing A] [Algebra F A] [Algebra E A]
    [IsScalarTower F E A] (z : A ⊗[E] (E ⊗[F] H)) :
    Algebra.TensorProduct.cancelBaseChange F E A A H z =
      Algebra.TensorProduct.cancelBaseChange F E E A H z := by
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | tmul e h => simp | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp [map_add, hu, hv]

@[instance_reducible]
private noncomputable def comoduleAlgebraRestrictScalars {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [IsScalarTower F E A]
    [ComoduleAlgebra E (E ⊗[F] H) A] : ComoduleAlgebra F H A where
  toComodule := Comodule.restrictScalars (R := F) (A := E) (C := H) (M := A)
  coact_one := by
    rw [Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply,
      cancelBaseChange_lin_eq_alg, ComoduleAlgebra.coact_one, map_one]
  coact_mul a b := by
    rw [Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply,
      Comodule.restrictScalarsCoact_apply, Comodule.restrictScalarsCoact_apply,
      cancelBaseChange_lin_eq_alg, cancelBaseChange_lin_eq_alg, cancelBaseChange_lin_eq_alg,
      ComoduleAlgebra.coact_mul, map_mul]

private lemma comoduleAlgebraRestrictScalars_coact {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [IsScalarTower F E A]
    [ComoduleAlgebra E (E ⊗[F] H) A] (a : A) :
    (comoduleAlgebraRestrictScalars (F := F) (H := H) (E := E) (A := A)).coact a =
      Algebra.TensorProduct.cancelBaseChange F E E A H
        (Comodule.coact (R := E) (C := E ⊗[F] H) a) := by
  change (Comodule.restrictScalars (R := F) (A := E) (C := H) (M := A)).coact a = _
  rw [Comodule.restrictScalars_coact, Comodule.restrictScalarsCoact_apply,
    cancelBaseChange_lin_eq_alg]

private noncomputable def torsorRestrictBaseField
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K) :
    PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K :=
  let _ : Algebra F T.carrier := RingHom.toAlgebra ((algebraMap E T.carrier).comp (algebraMap F E))
  have _ : IsScalarTower F E T.carrier := ⟨fun r e a ↦ by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_mul,
      mul_assoc]⟩
  have _ : IsScalarTower F K T.carrier := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap E T.carrier (algebraMap F E r) = algebraMap K T.carrier (algebraMap F K r)
    rw [IsScalarTower.algebraMap_apply F E K, IsScalarTower.algebraMap_apply E K T.carrier]
  let _ : ComoduleAlgebra F H T.carrier := comoduleAlgebraRestrictScalars (E := E)
  have hK (c : K) : algebraMap K T.carrier c ∈ ComoduleAlgebra.coinvariants F H T.carrier := by
    rw [ComoduleAlgebra.mem_coinvariants, comoduleAlgebraRestrictScalars_coact,
      ComoduleAlgebra.mem_coinvariants.mp (T.isHopfGaloisOver.algebraMap_mem_coinvariants c)]
    simp [Algebra.TensorProduct.one_def]
  let eCan := Algebra.TensorProduct.cancelBaseChange F E T.carrier T.carrier H
  have hgal : ComoduleAlgebra.galoisMap (R := F) (H := H) K hK =
      eCan.toAlgHom.comp (ComoduleAlgebra.galoisMap (R := E) (H := E ⊗[F] H) K
        T.isHopfGaloisOver.algebraMap_mem_coinvariants) := by
    apply Algebra.TensorProduct.ext'; intro a b
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ComoduleAlgebra.galoisMap_tmul,
      ComoduleAlgebra.galoisMap_tmul, map_mul, comoduleAlgebraRestrictScalars_coact,
      ← cancelBaseChange_carrier_eq, show eCan (a ⊗ₜ[E] (1 : E ⊗[F] H)) = a ⊗ₜ[F] 1 by
        simp [eCan, Algebra.TensorProduct.one_def]]
  { carrier := T.carrier
    isHopfGaloisOver := ⟨T.isHopfGaloisOver.faithfullyFlat, hK, by
      rw [hgal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact eCan.bijective.comp T.isHopfGaloisOver.bijective_galoisMap⟩ }

@[instance_reducible]
private noncomputable def comoduleAlgebraExtendBaseField {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [IsScalarTower F E A] [ComoduleAlgebra F H A]
    (hE : ∀ e : E, algebraMap E A e ∈ ComoduleAlgebra.coinvariants F H A) :
    ComoduleAlgebra E (E ⊗[F] H) A := by
  let coactE : A →ₐ[E] A ⊗[E] (E ⊗[F] H) :=
    (Algebra.TensorProduct.cancelBaseChange F E E A H).symm.toAlgHom.comp
      (ComoduleAlgebra.coactAlgHomOver E hE)
  have hcoactE (a : A) : coactE a =
      (Algebra.TensorProduct.cancelBaseChange F E E A H).symm
        (Comodule.coact (R := F) (C := H) a) := by simp [coactE]
  refine
    { toComodule :=
        { coact := coactE.toLinearMap
          coassoc := by
            ext a
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply, hcoactE]
            apply (TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor F E A H H).injective
            rw [TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor_lTensor_comul,
              cancelBaseChange_lin_eq_alg, AlgEquiv.apply_symm_apply]
            have hco := LinearMap.congr_fun (Comodule.coassoc (R := F) (C := H) (M := A)) a
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hco; rw [← hco]
            induction Comodule.coact (R := F) (C := H) a using TensorProduct.inductionOn with
            | tmul x h =>
              simp only [Algebra.TensorProduct.cancelBaseChange_symm_tmul, LinearMap.rTensor_tmul,
                AlgHom.toLinearMap_apply, hcoactE]
              induction Comodule.coact (R := F) (C := H) x using TensorProduct.inductionOn with
              | tmul y h' => simp | add u v hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
            | add u v hu hv => simp [map_add, hu, hv]
          lTensor_counit_comp_coact := by
            ext a
            simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
              AlgHom.toLinearMap_apply, hcoactE]
            apply (TensorProduct.AlgebraTensorModule.rid E E A).injective
            rw [← TensorProduct.rid_counit_cancelBaseChange, cancelBaseChange_lin_eq_alg,
              AlgEquiv.apply_symm_apply, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]
            have hc := congrArg (TensorProduct.rid F A)
              (LinearMap.congr_fun
                (Comodule.lTensor_counit_comp_coact (R := F) (C := H) (M := A)) a)
            simpa only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
              TensorProduct.rid_tmul, one_smul] using hc }
      coact_one := coactE.map_one, coact_mul := coactE.map_mul }

private lemma comoduleAlgebraExtendBaseField_coact {A : Type u} [CommRing A]
    [Algebra F A] [Algebra E A] [IsScalarTower F E A] [ComoduleAlgebra F H A]
    (hE : ∀ e : E, algebraMap E A e ∈ ComoduleAlgebra.coinvariants F H A) (a : A) :
    (comoduleAlgebraExtendBaseField hE).coact a =
      (Algebra.TensorProduct.cancelBaseChange F E E A H).symm
        (Comodule.coact (R := F) (C := H) a) := by
  change (Algebra.TensorProduct.cancelBaseChange F E E A H).symm
    (ComoduleAlgebra.coactAlgHomOver E hE a) = _
  rw [ComoduleAlgebra.coactAlgHomOver_apply]

private noncomputable def torsorExtendBaseField
    (S : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K) :
    PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K :=
  let _ : Algebra E S.carrier := RingHom.toAlgebra ((algebraMap K S.carrier).comp (algebraMap E K))
  have _ : IsScalarTower E K S.carrier := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower F E S.carrier := ⟨fun r e a ↦ by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_mul,
      ← mul_assoc]
    congr 1; rw [← IsScalarTower.algebraMap_apply F E K, ← IsScalarTower.algebraMap_apply F K]⟩
  have hE (e : E) : algebraMap E S.carrier e ∈ ComoduleAlgebra.coinvariants F H S.carrier :=
    S.isHopfGaloisOver.algebraMap_mem_coinvariants (algebraMap E K e)
  let _ : ComoduleAlgebra E (E ⊗[F] H) S.carrier := comoduleAlgebraExtendBaseField hE
  have hK (c : K) :
      algebraMap K S.carrier c ∈ ComoduleAlgebra.coinvariants E (E ⊗[F] H) S.carrier := by
    rw [ComoduleAlgebra.mem_coinvariants, comoduleAlgebraExtendBaseField_coact hE,
      ComoduleAlgebra.mem_coinvariants.mp (S.isHopfGaloisOver.algebraMap_mem_coinvariants c)]
    simp [Algebra.TensorProduct.one_def]
  let eCan := (Algebra.TensorProduct.cancelBaseChange F E S.carrier S.carrier H).symm
  have hgal : ComoduleAlgebra.galoisMap (R := E) (H := E ⊗[F] H) K hK =
      eCan.toAlgHom.comp (ComoduleAlgebra.galoisMap (R := F) (H := H) K
        S.isHopfGaloisOver.algebraMap_mem_coinvariants) := by
    apply Algebra.TensorProduct.ext'; intro a b
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ComoduleAlgebra.galoisMap_tmul,
      ComoduleAlgebra.galoisMap_tmul, map_mul, comoduleAlgebraExtendBaseField_coact hE,
      show eCan (a ⊗ₜ[F] 1) = a ⊗ₜ[E] (1 : E ⊗[F] H) by simp [eCan, Algebra.TensorProduct.one_def],
      show eCan (Comodule.coact (R := F) (C := H) b) =
        (Algebra.TensorProduct.cancelBaseChange F E E S.carrier H).symm
          (Comodule.coact (R := F) (C := H) b) from
        (Algebra.TensorProduct.cancelBaseChange F E E S.carrier H).injective <| by
          rw [AlgEquiv.apply_symm_apply, ← cancelBaseChange_carrier_eq, AlgEquiv.apply_symm_apply]]
  { carrier := S.carrier
    isHopfGaloisOver := ⟨S.isHopfGaloisOver.faithfullyFlat, hK, by
      rw [hgal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact eCan.bijective.comp S.isHopfGaloisOver.bijective_galoisMap⟩ }

private lemma torsorRestrictBaseField_coact
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K)
    (x : (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier) :
    let _ : Algebra E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier :=
      T.algebraBase
    have _ : IsScalarTower F E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier :=
      .of_algebraMap_eq fun _ ↦ rfl
    Comodule.coact (R := F) (C := H) x =
      Algebra.TensorProduct.cancelBaseChange F E E
        (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier H
        (Comodule.coact (R := E) (C := E ⊗[F] H) (M := T.carrier) x) := by
  let _ : Algebra E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier := T.algebraBase
  have _ : IsScalarTower F E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier :=
    .of_algebraMap_eq fun _ ↦ rfl
  let _ : ComoduleAlgebra E (E ⊗[F] H)
      (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier := T.comoduleAlgebra
  exact comoduleAlgebraRestrictScalars_coact (F := F) (H := H) (E := E)
    (A := (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier) x

private noncomputable def torsorEquivOfRestrict
    {T₁ T₂ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K}
    (φ : HopfGaloisTorsorEquiv (torsorRestrictBaseField (F := F) (H := H) (E := E) T₁)
      (torsorRestrictBaseField (F := F) (H := H) (E := E) T₂)) :
    HopfGaloisTorsorEquiv T₁ T₂ := by
  dsimp only [torsorRestrictBaseField] at φ
  refine { toAlgEquiv := φ.toAlgEquiv, map_coact' := fun x ↦ ?_ }
  let _ : Algebra F T₁.carrier :=
    RingHom.toAlgebra ((algebraMap E T₁.carrier).comp (algebraMap F E))
  let _ : Algebra F T₂.carrier :=
    RingHom.toAlgebra ((algebraMap E T₂.carrier).comp (algebraMap F E))
  have _ : IsScalarTower F E T₁.carrier := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F E T₂.carrier := .of_algebraMap_eq fun _ ↦ rfl
  apply (Algebra.TensorProduct.cancelBaseChange F E E T₂.carrier H).injective
  have hφ := φ.map_coact x
  rw [comoduleAlgebraRestrictScalars_coact, comoduleAlgebraRestrictScalars_coact] at hφ
  rw [hφ]
  induction Comodule.coact (R := E) (C := E ⊗[F] H) x using TensorProduct.inductionOn with
  | tmul a z =>
    induction z using TensorProduct.inductionOn with
    | tmul e h =>
      simp [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply E K T₁.carrier,
        IsScalarTower.algebraMap_apply E K T₂.carrier]
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add u v hu hv => simp [map_add, hu, hv]

private noncomputable def torsorRestrictBaseFieldBaseChange (σ : K →ₐ[E] L)
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K) :
    HopfGaloisTorsorEquiv
      (torsorRestrictBaseField (F := F) (H := H) (E := E) (T.baseChange σ))
      ((torsorRestrictBaseField (F := F) (H := H) (E := E) T).baseChange
        (σ.restrictScalars F)) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower E K L := .of_algebraMap_eq fun e ↦ (σ.commutes e).symm
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ ((σ.restrictScalars F).commutes r).symm
  rw [T.baseChange_eq_baseChangeOfAlgebra σ fun _ ↦ rfl,
    (torsorRestrictBaseField T).baseChange_eq_baseChangeOfAlgebra (σ.restrictScalars F)
      fun _ ↦ rfl]
  let T₁ := torsorRestrictBaseField (F := F) (H := H) (E := E) (T.baseChangeOfAlgebra L)
  let T₂ := (torsorRestrictBaseField (F := F) (H := H) (E := E) T).baseChangeOfAlgebra L
  let e : T₁.carrier ≃ₐ[L] T₂.carrier := AlgEquiv.refl
  refine { toAlgEquiv := e, map_coact' := fun z ↦ ?_ }
  let _ : Algebra E T₁.carrier := (T.baseChangeOfAlgebra L).algebraBase
  have _ : IsScalarTower F E T₁.carrier := .of_algebraMap_eq fun _ ↦ rfl
  rw [torsorRestrictBaseField_coact (F := F) (H := H) (E := E) (T.baseChangeOfAlgebra L) z]
  change ComoduleAlgebra.baseChangeCoact L
      (torsorRestrictBaseField (F := F) (H := H) (E := E)
        T).isHopfGaloisOver.algebraMap_mem_coinvariants z =
    Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
      (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
        (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants z))
  let _ : Algebra E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier := T.algebraBase
  have _ : IsScalarTower F E (torsorRestrictBaseField (F := F) (H := H) (E := E) T).carrier :=
    .of_algebraMap_eq fun _ ↦ rfl
  have hadd_R (a b : T₁.carrier ⊗[E] (E ⊗[F] H)) :
      Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
        (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H (a + b)) =
      Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
        (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H a) +
      Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
        (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H b) := by
    rw [map_add, map_add]
  induction z using TensorProduct.inductionOn with
  | tmul l a =>
    have h1 := ComoduleAlgebra.baseChangeCoact_tmul (B' := L)
      (torsorRestrictBaseField (F := F) (H := H) (E := E)
        T).isHopfGaloisOver.algebraMap_mem_coinvariants l a
    have h2 := ComoduleAlgebra.baseChangeCoact_tmul (B' := L)
      T.isHopfGaloisOver.algebraMap_mem_coinvariants l a
    refine h1.trans (Eq.trans ?_ (congrArg _ (congrArg _ h2)).symm)
    rw [torsorRestrictBaseField_coact (F := F) (H := H) (E := E) T a]
    induction Comodule.coact (R := E) (C := E ⊗[F] H) a using TensorProduct.inductionOn with
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | tmul c h =>
        let TR := torsorRestrictBaseField (F := F) (H := H) (E := E) T
        have hL1 := Algebra.TensorProduct.cancelBaseChange_tmul F E E TR.carrier H x c h
        have hL2 := Algebra.TensorProduct.assoc_symm_tmul (R := F) (S := K) (T := L) (A := L)
          (C := TR.carrier) (D := H) l (c • x) h
        have hR0 := Algebra.TensorProduct.assoc_symm_tmul (R := E) (S := K) (T := L) (A := L)
          (C := T.carrier) (D := E ⊗[F] H) l x (c ⊗ₜ[F] h)
        have hR1 := Algebra.TensorProduct.cancelBaseChange_tmul F E E T₁.carrier H (l ⊗ₜ[K] x) c h
        have hR2 := Algebra.TensorProduct.map_tmul (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
          (c • (l ⊗ₜ[K] x)) h
        have hsmul₀ : (l ⊗ₜ[K] (c • x) : L ⊗[K] T.carrier) = c • (l ⊗ₜ[K] x) := by
          rw [TensorProduct.smul_tmul', ← algebraMap_smul K c x, ← TensorProduct.smul_tmul,
            algebraMap_smul K c l]
        have hsmul : (l ⊗ₜ[K] (c • x) : T₂.carrier) = c • (l ⊗ₜ[K] x) := hsmul₀
        refine (congrArg _ (congrArg (l ⊗ₜ[K] ·) hL1)).trans (hL2.trans ?_)
        refine (congrArg (· ⊗ₜ[F] h) hsmul).trans ?_
        exact (hR2.trans (by rw [AlgHom.id_apply]; rfl)).symm.trans
          (congrArg _ (hR1.symm.trans (congrArg _ hR0.symm)))
      | add u v hu hv =>
        let TR := torsorRestrictBaseField (F := F) (H := H) (E := E) T
        have hL := (congrArg (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm
          (congrArg (l ⊗ₜ[K] ·)
            ((congrArg (Algebra.TensorProduct.cancelBaseChange F E E TR.carrier H)
                (TensorProduct.tmul_add x u v)).trans
              (map_add (Algebra.TensorProduct.cancelBaseChange F E E TR.carrier H) _ _)))).trans
          ((congrArg (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm
            (TensorProduct.tmul_add l _ _)).trans
            (map_add (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm _ _))
        have hR : Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
              (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
                ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm
                  (l ⊗ₜ[K] (x ⊗ₜ[E] (u + v))))) =
            Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
              (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
                ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm
                  (l ⊗ₜ[K] (x ⊗ₜ[E] u)))) +
            Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
              (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
                ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm
                  (l ⊗ₜ[K] (x ⊗ₜ[E] v)))) := by
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add]; exact hadd_R _ _
        exact hL.trans ((congrArg₂ (· + ·) hu hv).trans hR.symm)
    | add u v hu hv =>
      let TR := torsorRestrictBaseField (F := F) (H := H) (E := E) T
      have hL := (congrArg (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm
        (congrArg (l ⊗ₜ[K] ·)
          (map_add (Algebra.TensorProduct.cancelBaseChange F E E TR.carrier H) u v))).trans
        ((congrArg (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm
          (TensorProduct.tmul_add l _ _)).trans
          (map_add (Algebra.TensorProduct.assoc F K L L TR.carrier H).symm _ _))
      have hR : Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
            (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
              ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm
                (l ⊗ₜ[K] (u + v)))) =
          Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
            (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
              ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm (l ⊗ₜ[K] u))) +
          Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
            (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
              ((Algebra.TensorProduct.assoc E K L L T.carrier (E ⊗[F] H)).symm (l ⊗ₜ[K] v))) := by
        rw [TensorProduct.tmul_add, map_add]; exact hadd_R _ _
      exact hL.trans ((congrArg₂ (· + ·) hu hv).trans hR.symm)
  | add x y hx hy =>
    have h1 := map_add (ComoduleAlgebra.baseChangeCoact L
      (torsorRestrictBaseField (F := F) (H := H) (E := E)
        T).isHopfGaloisOver.algebraMap_mem_coinvariants) x y
    have h2 : Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
          (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
            (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants
              (x + y))) =
        Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
          (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
            (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants x)) +
        Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H)
          (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H
            (ComoduleAlgebra.baseChangeCoact L T.isHopfGaloisOver.algebraMap_mem_coinvariants y)) :=
      (congrArg (Algebra.TensorProduct.map (e.toAlgHom.restrictScalars F) (AlgHom.id F H))
        (congrArg (Algebra.TensorProduct.cancelBaseChange F E E T₁.carrier H)
          (map_add (ComoduleAlgebra.baseChangeCoact L
            T.isHopfGaloisOver.algebraMap_mem_coinvariants) x y))).trans (hadd_R _ _)
    exact h1.trans ((congrArg₂ (· + ·) hx hy).trans h2.symm)

private noncomputable def torsorRestrictExtendEquiv
    (S : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K) :
    HopfGaloisTorsorEquiv (torsorRestrictBaseField (F := F) (H := H) (E := E)
      (torsorExtendBaseField S)) S := by
  rcases S with @⟨A, cR, algF, algK, tower, comAlg, hHG⟩
  have halg : algF = RingHom.toAlgebra (((algebraMap K A).comp (algebraMap E K)).comp
      (algebraMap F E)) := Algebra.algebra_ext _ _ fun r ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply F E K, ← IsScalarTower.algebraMap_apply F K A]
  subst halg
  let _ : Algebra F A :=
    RingHom.toAlgebra (((algebraMap K A).comp (algebraMap E K)).comp (algebraMap F E))
  let SE := torsorExtendBaseField (F := F) (H := H) (E := E)
    { carrier := A, isHopfGaloisOver := hHG }
  let SF := torsorRestrictBaseField (F := F) (H := H) (E := E) SE
  refine { toAlgEquiv := (AlgEquiv.refl : SF.carrier ≃ₐ[K] A), map_coact' := fun x ↦ ?_ }
  let _ : Algebra E A := SE.algebraBase
  have _ : IsScalarTower F E A := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra E SF.carrier := SE.algebraBase
  have _ : IsScalarTower F E SF.carrier := .of_algebraMap_eq fun _ ↦ rfl
  rw [torsorRestrictBaseField_coact (F := F) (H := H) (E := E) SE x]
  have hSE : Comodule.coact (R := E) (C := E ⊗[F] H) (M := SE.carrier) x =
      (Algebra.TensorProduct.cancelBaseChange F E E A H).symm
        (Comodule.coact (R := F) (C := H) (M := A) x) :=
    comoduleAlgebraExtendBaseField_coact (F := F) (H := H) (E := E) (A := A) _ x
  rw [hSE]
  change Comodule.coact (R := F) (C := H) (M := A) x =
    Algebra.TensorProduct.map (AlgHom.id F A) (AlgHom.id F H)
      (Algebra.TensorProduct.cancelBaseChange F E E A H
        ((Algebra.TensorProduct.cancelBaseChange F E E A H).symm
          (Comodule.coact (R := F) (C := H) (M := A) x)))
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_id, AlgHom.id_apply]

private lemma trdeg_adjoin_intermediateField_le (K₀ : IntermediateField F K) :
    Algebra.trdeg E (IntermediateField.adjoin E (K₀ : Set K)) ≤ Algebra.trdeg F K₀ := by
  let K₁ : IntermediateField E K := IntermediateField.adjoin E (K₀ : Set K)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (A := K₀)
  let ι : K₀ →ₐ[F] K₁ :=
    { toFun := fun x ↦ ⟨x.1, IntermediateField.subset_adjoin E (K₀ : Set K) x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  have hK₀_alg : Algebra.IsAlgebraic (Algebra.adjoin F s) K₀ := by
    have h := hs.isAlgebraic; rwa [Subtype.range_coe] at h
  have hmem_alg (x : K₀) : IsAlgebraic (IntermediateField.adjoin E (ι '' s)) (ι x) := by
    let φ : Algebra.adjoin F s →+* IntermediateField.adjoin E (ι '' s) :=
      { toFun := fun a ↦ ⟨ι a.1, Algebra.adjoin_induction
          (fun y hy ↦ IntermediateField.subset_adjoin E _ ⟨y, hy, rfl⟩)
          (fun r ↦ by
            have hr : ι (algebraMap F K₀ r) = algebraMap E K₁ (algebraMap F E r) :=
              Subtype.ext (IsScalarTower.algebraMap_apply F E K r)
            rw [hr]; exact (IntermediateField.adjoin E (ι '' s)).algebraMap_mem (algebraMap F E r))
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) a.2⟩
        map_one' := Subtype.ext (map_one ι), map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
        map_zero' := Subtype.ext (map_zero ι), map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
    have hφ_inj : Function.Injective φ := fun _ _ hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : IntermediateField.adjoin E (ι '' s) ↦ (z.1 : K))
        hab))
    obtain ⟨p, hp0, hp_eval⟩ := hK₀_alg.isAlgebraic x
    refine ⟨p.map φ, (Polynomial.map_injective φ hφ_inj).ne_iff' (Polynomial.map_zero φ) |>.mpr hp0,
      ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (IntermediateField.adjoin E (ι '' s)) K₁).comp φ =
        ι.toRingHom.comp (algebraMap (Algebra.adjoin F s) K₀) := RingHom.ext fun _ ↦ rfl
    rw [hcomp]
    change Polynomial.eval₂ (ι.toRingHom.comp (algebraMap (Algebra.adjoin F s) K₀))
      (ι.toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin F s) K₀) ι.toRingHom x,
      ← Polynomial.aeval_def, hp_eval, map_zero]
  have hK₁_alg_A : Algebra.IsAlgebraic (IntermediateField.adjoin E (ι '' s)) K₁ := by
    let B : IntermediateField (IntermediateField.adjoin E (ι '' s)) K₁ :=
      IntermediateField.adjoin _ (Set.range ι)
    have htop : B = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have hK₁_le : K₁ ≤ (B.restrictScalars E).map K₁.val :=
        IntermediateField.adjoin_le_iff.mpr fun z hz ↦
          ⟨ι ⟨z, hz⟩, IntermediateField.subset_adjoin _ (Set.range ι) ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hK₁_le y.2; exact (Subtype.ext hwy : w = y) ▸ hw
    have hB : Algebra.IsAlgebraic (IntermediateField.adjoin E (ι '' s)) B :=
      IntermediateField.isAlgebraic_adjoin fun _ ⟨x, hx⟩ ↦ (hx ▸ hmem_alg x).isIntegral
    exact ⟨fun y ↦ by
      obtain ⟨p, hp0, hp⟩ := hB.isAlgebraic ⟨y, htop.symm ▸ trivial⟩
      have h1 := congrArg B.val hp; rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
      exact ⟨p, hp0, h1⟩⟩
  have _ : Algebra.IsAlgebraic (Algebra.adjoin E (ι '' s)) K₁ :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin E (ι '' s)) (IntermediateField.adjoin E (ι '' s)) K₁
  calc Algebra.trdeg E K₁ ≤ #(ι '' s) := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (ι '' s)
    _ ≤ #s := Cardinal.mk_image_le
    _ = Algebra.trdeg F K₀ := hs.cardinalMk_eq_trdeg

private theorem essentialDim_le_restrictBaseField
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K) :
    HopfTorsorClass.essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T) ≤
      HopfTorsorClass.essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk
        (torsorRestrictBaseField (F := F) (H := H) (E := E) T)) := by
  let TF := torsorRestrictBaseField (F := F) (H := H) (E := E) T
  obtain ⟨K₀, hdesc, htr⟩ :=
    HopfTorsorClass.exists_descendsTo_essentialDim
      (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk TF)
  obtain ⟨α₀, hα₀⟩ := (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  obtain ⟨S₀, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α₀
  let K₁ : IntermediateField E K := IntermediateField.adjoin E (K₀ : Set K)
  let ι : K₀ →ₐ[F] K₁ :=
    { toFun := fun x ↦ ⟨x.1, IntermediateField.subset_adjoin E (K₀ : Set K) x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  let S₁ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F H K₁ := S₀.baseChange ι
  let T₁ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor E (E ⊗[F] H) K₁ := torsorExtendBaseField S₁
  have hdesc₁ : (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T).DescendsTo K₁ := by
    refine (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
      ⟨PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T₁, ?_⟩
    rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_mk,
      PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff]
    have hcomp : (K₁.val.restrictScalars F).comp ι = K₀.val := AlgHom.ext fun _ ↦ rfl
    have hcls : PaperLib.AlgebraicGeometry.HopfTorsorClass.mk
        (torsorRestrictBaseField (T₁.baseChange K₁.val)) =
        PaperLib.AlgebraicGeometry.HopfTorsorClass.mk TF := by
      have h1 : PaperLib.AlgebraicGeometry.HopfTorsorClass.mk
          (torsorRestrictBaseField (T₁.baseChange K₁.val)) =
          (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk (torsorRestrictBaseField T₁)).baseChange
            (K₁.val.restrictScalars F) := by
        rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_mk,
          PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff]
        exact ⟨torsorRestrictBaseFieldBaseChange K₁.val T₁⟩
      have h2 : PaperLib.AlgebraicGeometry.HopfTorsorClass.mk (torsorRestrictBaseField T₁) =
        PaperLib.AlgebraicGeometry.HopfTorsorClass.mk S₁ :=
        PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff.mpr ⟨torsorRestrictExtendEquiv S₁⟩
      rw [h1, h2, show PaperLib.AlgebraicGeometry.HopfTorsorClass.mk S₁ =
        (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk S₀).baseChange ι from
        (PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_mk ι S₀).symm,
          ← PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp, hcomp, hα₀]
    exact (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff.mp hcls).elim
      fun φ ↦ ⟨torsorEquivOfRestrict φ⟩
  calc HopfTorsorClass.essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T)
      ≤ (Algebra.trdeg E K₁).toENat := HopfTorsorClass.essentialDim_le_of_descendsTo hdesc₁
    _ ≤ (Algebra.trdeg F K₀).toENat :=
        OrderHomClass.mono Cardinal.toENat (trdeg_adjoin_intermediateField_le K₀)
    _ = HopfTorsorClass.essentialDim (PaperLib.AlgebraicGeometry.HopfTorsorClass.mk TF) := htr

end BaseFieldRestriction

end AlgebraicGeometry

namespace HopfAlgebra

section BaseFieldMonotonicity

variable (F E H : Type u) [Field F] [Field E] [Algebra F E] [CommRing H] [HopfAlgebra F H]

/-- **Base-field monotonicity of essential dimension**:
$\mathrm{ed}_E(E \otimes_F H) \le \mathrm{ed}_F(H)$ for every field extension $E/F$. -/
theorem essentialDim_baseChange_le : essentialDim E (E ⊗[F] H) ≤ essentialDim F H := by
  rw [essentialDim_le_iff]; intro K _ _ α
  obtain ⟨T, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  have _ : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgebraicGeometry.essentialDim_le_restrictBaseField T).trans
    (essentialDim_le_essentialDim _)

/-- **Base-field monotonicity of essential $p$-dimension**:
$\mathrm{ed}_E(E \otimes_F H; p) \le \mathrm{ed}_F(H; p)$ for every field extension $E/F$. -/
theorem essentialDimAt_baseChange_le (p : ℕ) :
    essentialDimAt E (E ⊗[F] H) p ≤ essentialDimAt F H p := by
  rw [essentialDimAt_le_iff]; intro K _ _ hK α
  obtain ⟨T, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  have _ : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgebraicGeometry.essentialDim_le_restrictBaseField T).trans
    (essentialDim_le_essentialDimAt hK _)

private noncomputable def constantGroupBaseChangeBialgEquiv (Γ : Type) [Group Γ] [Finite Γ] :
    E ⊗[F] ConstantGroup.coordinateRing F Γ ≃ₐc[E] ConstantGroup.coordinateRing E Γ := by
  let φ : E ⊗[F] ConstantGroup.coordinateRing F Γ →ₐc[E] ConstantGroup.coordinateRing E Γ :=
    (ConstantGroup.bialgHomEquiv E (E ⊗[F] ConstantGroup.coordinateRing F Γ) Γ).symm
      ((AlgHom.pointsBaseChange E).comp (ConstantGroup.toPoints F Γ))
  have hcomp : (ConstantGroup.functionAlgEquiv E Γ).toAlgHom.comp φ.toAlgHom =
      AlgHom.pi fun g ↦
        ((AlgHom.pointsBaseChange E).comp (ConstantGroup.toPoints F Γ) g).ofConv :=
    AlgHom.ext fun x ↦ funext fun g ↦ by
      change ConstantGroup.functionAlgEquiv E Γ (φ x) g = _
      rw [ConstantGroup.functionAlgEquiv_apply,
        ConstantGroup.bialgHomEquiv_symm_apply_ofConv_single]; rfl
  have hbij : Function.Bijective φ := by
    have hpi := ConstantGroup.pi_pointsBaseChange_toPoints_bijective F Γ E
    rw [← hcomp] at hpi
    exact (EquivLike.comp_bijective _ (ConstantGroup.functionAlgEquiv E Γ)).mp hpi
  exact BialgEquiv.ofBijective φ hbij

/-- Base-field monotonicity of essential dimension for constant finite groups:
$\mathrm{ed}_E(\Gamma) \le \mathrm{ed}_F(\Gamma)$ for every field extension $E/F$. -/
theorem essentialDim_coordinateRing_le (Γ : Type) [Group Γ] [Finite Γ] :
    essentialDim E (ConstantGroup.coordinateRing E Γ) ≤
      essentialDim F (ConstantGroup.coordinateRing F Γ) := by
  rw [← essentialDim_eq_of_bialgEquiv (constantGroupBaseChangeBialgEquiv F E Γ)]
  exact essentialDim_baseChange_le F E (ConstantGroup.coordinateRing F Γ)

/-- Base-field monotonicity of essential $p$-dimension for constant finite groups:
$\mathrm{ed}_E(\Gamma; p) \le \mathrm{ed}_F(\Gamma; p)$ for every field extension $E/F$. -/
theorem essentialDimAt_coordinateRing_le (Γ : Type) [Group Γ] [Finite Γ] (p : ℕ) :
    essentialDimAt E (ConstantGroup.coordinateRing E Γ) p ≤
      essentialDimAt F (ConstantGroup.coordinateRing F Γ) p := by
  rw [← essentialDimAt_eq_of_bialgEquiv (constantGroupBaseChangeBialgEquiv F E Γ) p]
  exact essentialDimAt_baseChange_le F E (ConstantGroup.coordinateRing F Γ) p

end BaseFieldMonotonicity

end HopfAlgebra

end
