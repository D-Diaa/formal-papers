module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.Polarization
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.DeligneAxioms
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.ReflexField
public import TauCeti.Geometry.Hodge.RationalSubstructure

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Geometry.Hodge.HodgeForm
import TauCeti.Geometry.Hodge.WeilOperator
import TauCeti.Geometry.Hodge.WeightOne.Standard
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Deligne Torus Cocharacters, Cartan Involution Positivity, and Reflex Field Algebra

Algebraic theory of Deligne's torus $\mathbb{S}$, rationally polarized pure Hodge representations
(`PolarizedDeligneRep` / `DeligneTorusRepDatum`), Cartan involution positivity, Tannakian
Mumford–Tate and Hodge groups, reflex-field Galois stabilizers, and non-degenerate witnesses,
all proved under standard Lean axioms.
-/
public section
namespace NumberTheory.DeligneTorusConeLattice
open IsBaseChange TauCeti TauCeti.Hodge
open scoped ComplexOrder TensorProduct
universe u v w

/-! ### 1. Weil-Restriction Deligne Torus Character and Cocharacter Splitting -/

section DeligneTorusAlgebra
/-- Complex embedding $\mathbb{S}(\mathbb{R}) \hookrightarrow \mathbb{S}(\mathbb{C})$. -/
def deligneComplexEmbed : ℂˣ →* ℂˣ × ℂˣ where
  toFun z := (z, Units.map (starRingEnd ℂ).toMonoidHom z)
  map_one' := (by simp); map_mul' _ _ := (by simp)

@[simp, grind =] theorem deligneComplexEmbed_apply (z : ℂˣ) :
    deligneComplexEmbed z = (z, Units.map (starRingEnd ℂ).toMonoidHom z) := by
  rw [deligneComplexEmbed]; rfl

theorem deligneComplexEmbed_injective : Function.Injective deligneComplexEmbed :=
  fun _ _ h ↦ congrArg Prod.fst h

/-- Algebraic character $\chi_{p,q}(z_1, z_2) = z_1^p z_2^q$ on $\mathbb{S}(\mathbb{C})$. -/
def deligneCharEval (p q : ℤ) : ℂˣ × ℂˣ →* ℂˣ where
  toFun x := x.1 ^ p * x.2 ^ q; map_one' := (by simp)
  map_mul' _ _ := (by simp [mul_zpow]; ac_rfl)

@[simp, grind =] theorem deligneCharEval_apply (p q : ℤ) (x : ℂˣ × ℂˣ) :
    deligneCharEval p q x = x.1 ^ p * x.2 ^ q := by rw [deligneCharEval]; rfl

theorem deligneCharEval_comp_embed_apply (p q : ℤ) (z : ℂˣ) :
    ((deligneCharEval p q (deligneComplexEmbed z) : ℂˣ) : ℂ) =
      (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q := by simp

theorem deligneCharEval_comp_embed_injective {p q p' q' : ℤ}
    (h : (deligneCharEval p q).comp deligneComplexEmbed =
      (deligneCharEval p' q').comp deligneComplexEmbed) : p = p' ∧ q = q' :=
  TauCeti.Hodge.deligneCharacter_injective fun z ↦ by
    simpa [deligneCharEval_comp_embed_apply] using
      congrArg (fun u : ℂˣ ↦ (u : ℂ)) (DFunLike.congr_fun h z)

/-- Holomorphic Hodge cocharacter $\mu(z) = (z, 1)$ and conjugate $\bar{\mu}(z) = (1, z)$. -/
def deligneHodgeCochar : ℂˣ →* ℂˣ × ℂˣ where
  toFun z := (z, 1); map_one' := rfl; map_mul' _ _ := (by simp)

@[simp, grind =] theorem deligneHodgeCochar_apply (z : ℂˣ) :
    deligneHodgeCochar z = (z, 1) := by rw [deligneHodgeCochar]; rfl

/-- Conjugate Hodge cocharacter $\bar{\mu}(z) = (1, z)$ on $\mathbb{S}(\mathbb{C})$. -/
def deligneConjHodgeCochar : ℂˣ →* ℂˣ × ℂˣ where
  toFun z := (1, z); map_one' := rfl; map_mul' _ _ := (by simp)

@[simp, grind =] theorem deligneConjHodgeCochar_apply (z : ℂˣ) :
    deligneConjHodgeCochar z = (1, z) := by rw [deligneConjHodgeCochar]; rfl

/-- Real weight cocharacter $w : \mathbb{R}^\times \to \mathbb{C}^\times$. -/
def deligneWeightCochar : ℝˣ →* ℂˣ := Units.map (Complex.ofRealHom : ℝ →* ℂ)

@[simp, grind =] theorem coe_deligneWeightCochar_apply (r : ℝˣ) :
    ((deligneWeightCochar r : ℂˣ) : ℂ) = ((r : ℝ) : ℂ) := by rw [deligneWeightCochar]; rfl

/-- Character-cocharacter pairing $\langle (p, q), (a, b) \rangle = p a + q b$. -/
def deligneCharCocharPairing : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun pq :=
    { toFun := fun ab ↦ pq.1 * ab.1 + pq.2 * ab.2
      map_add' := fun _ _ ↦ (by dsimp; ring), map_smul' := fun _ _ ↦ (by simp; ring) }
  map_add' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ by dsimp; ring
  map_smul' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring

@[simp, grind =] theorem deligneCharCocharPairing_apply (p q a b : ℤ) :
    deligneCharCocharPairing (p, q) (a, b) = p * a + q * b := by rw [deligneCharCocharPairing]; rfl

theorem deligneHodgeCochar_mul_conjHodgeCochar_star (z : ℂˣ) :
    deligneHodgeCochar z * deligneConjHodgeCochar (Units.map (starRingEnd ℂ).toMonoidHom z) =
      deligneComplexEmbed z := by ext <;> simp

theorem deligneHodgeCochar_mul_conjHodgeCochar_ofReal (r : ℝˣ) :
    deligneHodgeCochar (deligneWeightCochar r) * deligneConjHodgeCochar (deligneWeightCochar r) =
      deligneComplexEmbed (deligneWeightCochar r) := by ext <;> simp
end DeligneTorusAlgebra

/-! ### 2. `PolarizedDeligneRep` (`DeligneTorusRepDatum`) and Rational Polarizations -/

section RepDatum
variable {V : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ}
/-- Bundled rationally polarized pure weight-$n$ Hodge representation of $\mathbb{S}$. -/
@[ext] structure PolarizedDeligneRep (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) where
  /-- Pure weight-$n$ Hodge structure on $(V, V_{\mathbb{C}})$. -/
  hs : TauCeti.Hodge.HodgeStructure hℂ n
  /-- Rational Hodge–Riemann polarization on $V_{\mathbb{Q}}$. -/
  pol : TauCeti.Hodge.RatPolarization hℚ hℂ hs

/-- Public alias for `PolarizedDeligneRep`. -/
abbrev DeligneTorusRepDatum (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ) :=
  PolarizedDeligneRep hℚ hℂ n
namespace PolarizedDeligneRep
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
/-- Construct a `PolarizedDeligneRep` from an integral polarization `P`. -/
@[expose] noncomputable def ofIntegral (hℚ : IsBaseChange ℚ ιℚ)
    {hs : TauCeti.Hodge.HodgeStructure hℂ n} (P : TauCeti.Hodge.Polarization hℂ hs) :
    PolarizedDeligneRep hℚ hℂ n :=
  ⟨hs, ⟨IsBaseChange.bilinForm hℚ P.Qint, P.isPolarization.isRatPolarization hℚ⟩⟩
section WithRep
variable (D : PolarizedDeligneRep hℚ hℂ n)
/-- Deligne torus representation $h : \mathbb{C}^\times \to \mathrm{GL}(V_{\mathbb{C}})$. -/
@[expose] noncomputable def torusRep : ℂˣ →* (Vℂ ≃ₗ[ℂ] Vℂ) := D.hs.deligneTorusRep

/-- Holomorphic Hodge cocharacter $\mu : \mathbb{C}^\times \to \mathrm{GL}(V_{\mathbb{C}})$. -/
@[expose] noncomputable def hodgeCochar : ℂˣ →* (Vℂ ≃ₗ[ℂ] Vℂ) :=
  Hodge.HodgeStructureOn.hodgeCochar D.hs

/-- Conjugate Hodge cocharacter $\bar{\mu}$ on $V_{\mathbb{C}}$. -/
@[expose] noncomputable def conjHodgeCochar : ℂˣ →* (Vℂ ≃ₗ[ℂ] Vℂ) :=
  Hodge.HodgeStructureOn.conjHodgeCochar D.hs

/-- Complex weight cocharacter $w : \mathbb{C}^\times \to \mathrm{GL}(V_{\mathbb{C}})$. -/
@[expose] noncomputable def weightCochar : ℂˣ →* (Vℂ ≃ₗ[ℂ] Vℂ) :=
  Hodge.HodgeStructureOn.weightCochar D.hs

/-- Rational weight cocharacter $w_{\mathbb{Q}}(q) = q^{-n}\mathrm{id}$ on $V_{\mathbb{Q}}$. -/
noncomputable def rationalWeightCochar : ℚˣ →* (Vℚ ≃ₗ[ℚ] Vℚ) :=
  let _ := D.hs
  { toFun := fun q ↦ q ^ (-n) • LinearEquiv.refl ℚ Vℚ, map_one' := (by ext x; simp)
    map_mul' := fun _ _ ↦ (by
      ext x; simp [Units.val_zpow_eq_zpow_val, mul_zpow, smul_smul, mul_comm]) }

@[simp, grind =] theorem rationalWeightCochar_apply (q : ℚˣ) (x : Vℚ) :
    D.rationalWeightCochar q x = (q : ℚ) ^ (-n) • x := by
  change (q ^ (-n) • LinearEquiv.refl ℚ Vℚ) x = _; simp [Units.val_zpow_eq_zpow_val]

/-- Complexified polarization bilinear form $Q_{\mathbb{C}}$ on $V_{\mathbb{C}}$. -/
@[expose] noncomputable def Q : LinearMap.BilinForm ℂ Vℂ := ratBilinFormToComplex hℚ hℂ D.pol.S

/-- Positive-definite Hermitian Hodge form $H$ on $V_{\mathbb{C}}$. -/
@[expose] noncomputable def hodgeForm : Vℂ →ₛₗ[starRingEnd ℂ] Vℂ →ₗ[ℂ] ℂ := D.pol.hodgeForm

@[simp, grind =] theorem hodgeForm_apply (u v : Vℂ) :
    D.hodgeForm u v = D.Q (D.hs.weilOperator (latticeConj hℂ u)) v := D.pol.hodgeForm_apply u v

theorem hodgeForm_self_pos {x : Vℂ} (hx : x ≠ 0) : 0 < D.hodgeForm x x :=
    D.pol.hodgeForm_self_pos hx

theorem Q_weilOperator_self_pos_of_mem_realPoints {u : Vℂ}
    (hu : u ∈ TauCeti.realPoints (latticeConj hℂ)) (hu0 : u ≠ 0) :
    0 < D.Q (D.hs.weilOperator u) u := by
  simpa [D.hodgeForm_apply, TauCeti.mem_realPoints.mp hu] using D.hodgeForm_self_pos hu0

/-- Adjoint action $\mathrm{Ad}(C_H)$ on $\mathrm{End}_{\mathbb{C}}(V_{\mathbb{C}})$. -/
@[expose] noncomputable def weilAdjoint : (Vℂ →ₗ[ℂ] Vℂ) →ₗ[ℂ] (Vℂ →ₗ[ℂ] Vℂ) :=
  Hodge.HodgeStructureOn.weilAdjoint D.hs

/-- Antilinear Cartan involution $\theta(X) = \mathrm{Ad}(C_H)(\bar{X})$. -/
noncomputable def cartanInvolution : (Vℂ →ₗ[ℂ] Vℂ) →ₗ⋆[ℂ] (Vℂ →ₗ[ℂ] Vℂ) :=
  D.weilAdjoint.comp
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv.toLinearMap

theorem cartanInvolution_apply (X : Vℂ →ₗ[ℂ] Vℂ) :
    D.cartanInvolution X =
      D.weilAdjoint (((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X) := by
  rw [cartanInvolution]; rfl

@[simp] theorem cartanInvolution_cartanInvolution (X : Vℂ →ₗ[ℂ] Vℂ) :
    D.cartanInvolution (D.cartanInvolution X) = X := by
  simp only [cartanInvolution_apply, weilAdjoint]; rw [Hodge.HodgeStructureOn.conj_weilAdjoint,
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).involutive,
    Hodge.HodgeStructureOn.weilAdjoint_weilAdjoint]

/-- Complex Lie algebra $\mathfrak{g}_{\mathbb{C}}$ of infinitesimal isometries. -/
noncomputable def infinitesimalIsometries : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ) where
  carrier := {X | ∀ u v : Vℂ, D.Q (X u) v + D.Q u (X v) = 0}
  add_mem' {_ _} hX hY u v := (by
    simp only [LinearMap.add_apply, map_add]; linear_combination hX u v + hY u v)
  zero_mem' _ _ := (by simp)
  smul_mem' c {_} hX u v := (by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]; linear_combination c * hX u v)

@[simp, grind =] theorem mem_infinitesimalIsometries_iff (X : Vℂ →ₗ[ℂ] Vℂ) :
    X ∈ D.infinitesimalIsometries ↔ ∀ u v : Vℂ, D.Q (X u) v + D.Q u (X v) = 0 := Iff.rfl

/-- Real Lie algebra $\mathfrak{g}_{\mathbb{R}}$ of real infinitesimal isometries. -/
noncomputable def realInfinitesimalIsometries : Submodule ℝ (Vℂ →ₗ[ℂ] Vℂ) where
  carrier := {X | X ∈ D.infinitesimalIsometries ∧
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X = X}
  add_mem' {_ _} hX hY := ⟨D.infinitesimalIsometries.add_mem hX.1 hY.1, by rw [map_add, hX.2, hY.2]⟩
  zero_mem' := ⟨D.infinitesimalIsometries.zero_mem, map_zero _⟩
  smul_mem' r {X} hX := ⟨D.infinitesimalIsometries.smul_mem (r : ℂ) hX.1,
    by rw [show (r : ℝ) • X = (r : ℂ) • X from rfl, map_smulₛₗ, Complex.conj_ofReal, hX.2]⟩

@[simp, grind =] theorem mem_realInfinitesimalIsometries_iff (X : Vℂ →ₗ[ℂ] Vℂ) :
    X ∈ D.realInfinitesimalIsometries ↔ X ∈ D.infinitesimalIsometries ∧
      ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X = X := Iff.rfl

theorem conj_mem_infinitesimalIsometries {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ D.infinitesimalIsometries) :
    ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X ∈
      D.infinitesimalIsometries := fun u v ↦ by
  have h1 := congrArg (starRingEnd ℂ) (hX (latticeConj hℂ u) (latticeConj hℂ v))
  rw [map_add, map_zero, Q, ← ratBilinFormToComplex_latticeConj,
    ← ratBilinFormToComplex_latticeConj] at h1
  simpa only [Q, Conjugation.internalHom_toEquiv_apply_apply,
    latticeConjugation_toEquiv_apply, latticeConj_apply_apply] using h1

private theorem weilOperator_symm_eq (w : Vℂ) :
    D.hs.weilOperator (D.hs.weilOperatorEquiv.symm w) = w := by
  rw [← D.hs.weilOperatorEquiv_apply, LinearEquiv.apply_symm_apply]

theorem weilAdjoint_mem_infinitesimalIsometries {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ D.infinitesimalIsometries) : D.weilAdjoint X ∈ D.infinitesimalIsometries :=
      fun u v ↦ by
  have horth : D.Q.IsOrthogonal D.hs.weilOperator :=
    D.pol.isRatPolarization.isOrthogonal_weilOperator
  have h1 := horth (X (D.hs.weilOperatorEquiv.symm u)) (D.hs.weilOperatorEquiv.symm v)
  have h2 := horth (D.hs.weilOperatorEquiv.symm u) (X (D.hs.weilOperatorEquiv.symm v))
  rw [D.weilOperator_symm_eq v] at h1; rw [D.weilOperator_symm_eq u] at h2
  simp_rw [weilAdjoint, Hodge.HodgeStructureOn.weilAdjoint_apply_apply]
  change D.Q (D.hs.weilOperator (X (D.hs.weilOperatorEquiv.symm u))) v +
    D.Q u (D.hs.weilOperator (X (D.hs.weilOperatorEquiv.symm v))) = 0
  rw [h1, h2]; exact hX (D.hs.weilOperatorEquiv.symm u) (D.hs.weilOperatorEquiv.symm v)
end WithRep
theorem ofIntegral_infinitesimalIsometries (hℚ : IsBaseChange ℚ ιℚ)
    {hs : TauCeti.Hodge.HodgeStructure hℂ n} (P : TauCeti.Hodge.Polarization hℂ hs) :
    (ofIntegral hℚ P).infinitesimalIsometries = P.infinitesimalIsometries := by
  ext X; simp only [mem_infinitesimalIsometries_iff, Q, ofIntegral, ratBilinFormToComplex_bilinForm,
    TauCeti.Hodge.Polarization.mem_infinitesimalIsometries_iff, Polarization.Q_def]
end PolarizedDeligneRep
end RepDatum

/-! ### 3. Cartan Involution Positivity (`hodgeWeightCochar_cartanInvolution_posDef`) -/

section CartanPositivity
variable {V : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
theorem PolarizedDeligneRep.hodgeForm_apply_add_cartanInvolution
    (D : PolarizedDeligneRep hℚ hℂ n) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ D.infinitesimalIsometries) (u v : Vℂ) :
    D.hodgeForm (X u) v + D.hodgeForm u (D.cartanInvolution X v) = 0 := by
  let barX := ((latticeConjugation hℂ).internalHom (latticeConjugation hℂ)).toEquiv X
  have horth : D.Q.IsOrthogonal D.hs.weilOperator :=
    D.pol.isRatPolarization.isOrthogonal_weilOperator
  have h1 := horth (latticeConj hℂ (X u)) (D.hs.weilOperatorEquiv.symm v)
  rw [D.weilOperator_symm_eq v] at h1
  rw [D.hodgeForm_apply, D.hodgeForm_apply, D.cartanInvolution_apply,
    PolarizedDeligneRep.weilAdjoint, Hodge.HodgeStructureOn.weilAdjoint_apply_apply]
  change D.Q (D.hs.weilOperator (latticeConj hℂ (X u))) v + D.Q (D.hs.weilOperator
    (latticeConj hℂ u)) (D.hs.weilOperator (barX (D.hs.weilOperatorEquiv.symm v))) = 0
  rw [horth, h1, show latticeConj hℂ (X u) = barX (latticeConj hℂ u) by
    simp [barX, Conjugation.internalHom_toEquiv_apply_apply, latticeConjugation_toEquiv_apply]]
  exact D.conj_mem_infinitesimalIsometries hX (latticeConj hℂ u) _

theorem PolarizedDeligneRep.hodgeForm_neg_cartanInvolution_self
    (D : PolarizedDeligneRep hℚ hℂ n) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ D.infinitesimalIsometries) (v : Vℂ) :
    D.hodgeForm v ((-(D.cartanInvolution X)) (X v)) = D.hodgeForm (X v) (X v) := by
  have h := D.hodgeForm_apply_add_cartanInvolution hX v (X v)
  simp only [LinearMap.neg_apply, map_neg]; linear_combination -h

theorem PolarizedDeligneRep.neg_cartanInvolution_comp_self_eq_zero_iff
    (D : PolarizedDeligneRep hℚ hℂ n) {X : Vℂ →ₗ[ℂ] Vℂ} (hX : X ∈ D.infinitesimalIsometries) :
    (-(D.cartanInvolution X)) ∘ₗ X = 0 ↔ X = 0 := by
  refine ⟨fun hcomp ↦ LinearMap.ext fun v ↦ D.pol.hodgeForm_self_eq_zero_iff.mp ?_,
    fun h ↦ by subst h; simp⟩
  change D.hodgeForm (X v) (X v) = 0; rw [← D.hodgeForm_neg_cartanInvolution_self hX v,
    show (-(D.cartanInvolution X)) (X v) = 0 by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomp v, map_zero]

theorem PolarizedDeligneRep.cartanTrace_self_pos [Module.Free ℤ V] [Module.Finite ℤ V]
    (D : PolarizedDeligneRep hℚ hℂ n) {X : Vℂ →ₗ[ℂ] Vℂ}
    (hX : X ∈ D.infinitesimalIsometries) (hX0 : X ≠ 0) :
    0 < (LinearMap.trace ℂ Vℂ ((-(D.cartanInvolution X)) ∘ₗ X)).re ∧
      (LinearMap.trace ℂ Vℂ ((-(D.cartanInvolution X)) ∘ₗ X)).im = 0 := by classical
  let _ : FiniteDimensional ℂ Vℂ := Module.Finite.of_basis (hℂ.basis (Module.Free.chooseBasis ℤ V))
  have hnn (x : Vℂ) : 0 ≤ D.hodgeForm x x :=
    if hx : x = 0 then by simp [hx] else (D.hodgeForm_self_pos hx).le
  let c : InnerProductSpace.Core ℂ Vℂ :=
    { inner := fun x y ↦ D.hodgeForm x y, conj_inner_symm := fun x y ↦ D.pol.isSymm_hodgeForm.eq y x
      re_inner_nonneg := fun x ↦ (Complex.le_def.mp (hnn x)).1
      definite := fun x hx ↦ D.pol.hodgeForm_self_eq_zero_iff.mp hx
      add_left := fun _ _ _ ↦ (by simp), smul_left := fun _ _ _ ↦ (by simp [map_smulₛₗ]) }
  let _ : NormedAddCommGroup Vℂ := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ Vℂ := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℂ Vℂ
  have htr : LinearMap.trace ℂ Vℂ ((-(D.cartanInvolution X)) ∘ₗ X) =
      ∑ i, D.hodgeForm (X (b i)) (X (b i)) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ ↦ D.hodgeForm_neg_cartanInvolution_self hX (b i)
  obtain ⟨i₀, hi₀⟩ : ∃ i, X (b i) ≠ 0 := by
    by_contra hall; push Not at hall; exact hX0 (b.toBasis.ext fun i ↦ by simpa using hall i)
  refine ⟨?_, ?_⟩
  · rw [htr, Complex.re_sum]; exact Finset.sum_pos' (fun i _ ↦ (Complex.le_def.mp (hnn _)).1)
      ⟨i₀, Finset.mem_univ i₀, (Complex.lt_def.mp (D.hodgeForm_self_pos hi₀)).1⟩
  · rw [htr, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦ ((Complex.le_def.mp (hnn (X (b i)))).2).symm

/-- **Cartan Involution Positivity Theorem**. -/
theorem hodgeWeightCochar_cartanInvolution_posDef [Module.Free ℤ V] [Module.Finite ℤ V]
    (D : PolarizedDeligneRep hℚ hℂ n) :
    (∀ (q : ℚˣ) (z : ℂˣ) (x : Vℂ),
        D.weightCochar (Units.map (Rat.castHom ℂ : ℚ →* ℂ) q) (D.torusRep z x) =
          D.torusRep z (D.weightCochar (Units.map (Rat.castHom ℂ : ℚ →* ℂ) q) x)) ∧
      (∀ (q : ℚˣ) (X : Vℂ →ₗ[ℂ] Vℂ),
        (D.weightCochar (Units.map (Rat.castHom ℂ : ℚ →* ℂ) q)).toLinearMap ∘ₗ
          D.cartanInvolution X ∘ₗ
          (D.weightCochar (Units.map (Rat.castHom ℂ : ℚ →* ℂ) q)).symm.toLinearMap =
            D.cartanInvolution X) ∧
      (∀ x : Vℂ, x ≠ 0 → 0 < D.hodgeForm x x) ∧
      (∀ u : Vℂ, u ∈ TauCeti.realPoints (latticeConj hℂ) → u ≠ 0 →
        0 < D.Q (D.hs.weilOperator u) u) ∧
      (∀ X ∈ D.infinitesimalIsometries, (-(D.cartanInvolution X)) ∘ₗ X = 0 ↔ X = 0) ∧
      (∀ X ∈ D.infinitesimalIsometries, X ≠ 0 →
        0 < (LinearMap.trace ℂ Vℂ ((-(D.cartanInvolution X)) ∘ₗ X)).re ∧
          (LinearMap.trace ℂ Vℂ ((-(D.cartanInvolution X)) ∘ₗ X)).im = 0) ∧
      (∀ X ∈ D.realInfinitesimalIsometries, X ≠ 0 →
        0 < (LinearMap.trace ℂ Vℂ ((-(D.weilAdjoint X)) ∘ₗ X)).re ∧
          (LinearMap.trace ℂ Vℂ ((-(D.weilAdjoint X)) ∘ₗ X)).im = 0) := by
  refine ⟨fun q z x ↦ by simp [PolarizedDeligneRep.weightCochar, map_smul], ?_,
    fun _ hx ↦ D.hodgeForm_self_pos hx,
    fun _ hu hu0 ↦ D.Q_weilOperator_self_pos_of_mem_realPoints hu hu0,
    fun _ hX ↦ D.neg_cartanInvolution_comp_self_eq_zero_iff hX,
    fun _ hX hX0 ↦ D.cartanTrace_self_pos hX hX0, fun X hX hX0 ↦ ?_⟩
  · intro q X; ext v; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      PolarizedDeligneRep.weightCochar, Hodge.HodgeStructureOn.weightCochar_apply,
      Hodge.HodgeStructureOn.weightCochar_symm_apply, map_smul, smul_smul]
    rw [← zpow_add₀ (Units.ne_zero _), add_neg_cancel, zpow_zero, one_smul]
  · rw [show D.weilAdjoint X = D.cartanInvolution X by
      rw [D.cartanInvolution_apply, ((D.mem_realInfinitesimalIsometries_iff X).mp hX).2]]
    exact D.cartanTrace_self_pos ((D.mem_realInfinitesimalIsometries_iff X).mp hX).1 hX0
end CartanPositivity

/-! ### 4. Tannakian Mumford–Tate and Special Mumford–Tate (Hodge) Group Closure Properties -/

section MumfordTateTannakian
variable {V : Type u} {Vℚ : Type v} {Vℂ : Type w}
  [AddCommGroup V] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : V →ₗ[ℤ] Vℚ} {ιℂ : V →ₗ[ℤ] Vℂ}
/-- Mixed $(a, b)$-tensors on a module $M$ over $R$. -/
abbrev MixedTensor (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (a b : ℕ) : Type _ := (Fin a → Module.Dual R M) →ₘₗ[R] ((Fin b → M) →ₘₗ[R] R)
section MixedTensorAct
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a b : ℕ}
/-- Action of `g : M ≃ₗ[R] M` on `MixedTensor R M a b`. -/
def mixedTensorAct (g : M ≃ₗ[R] M) (T : MixedTensor R M a b) : MixedTensor R M a b :=
  LinearMap.compMultilinearMap
    { toFun := fun f ↦ f.compLinearMap (fun _ ↦ g.symm.toLinearMap)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (T.compLinearMap (fun _ ↦ g.toLinearMap.dualMap))

@[simp, grind =] theorem mixedTensorAct_apply (g : M ≃ₗ[R] M) (T : MixedTensor R M a b)
    (α : Fin a → Module.Dual R M) (v : Fin b → M) :
    mixedTensorAct g T α v = T (fun k ↦ (α k).comp g.toLinearMap) (fun l ↦ g.symm (v l)) := by
  rw [mixedTensorAct]; rfl

/-- Linear map `mixedTensorAct g` on `MixedTensor R M a b`. -/
def mixedTensorActLinearMap (g : M ≃ₗ[R] M) :
    MixedTensor R M a b →ₗ[R] MixedTensor R M a b where
  toFun := mixedTensorAct g; map_add' _ _ := (by ext α v; simp)
  map_smul' _ _ := (by ext α v; simp)

@[simp, grind =] theorem mixedTensorActLinearMap_apply (g : M ≃ₗ[R] M) (T : MixedTensor R M a b) :
    mixedTensorActLinearMap g T = mixedTensorAct g T := by rw [mixedTensorActLinearMap]; rfl

@[simp] theorem mixedTensorAct_one (T : MixedTensor R M a b) :
    mixedTensorAct (1 : M ≃ₗ[R] M) T = T := by ext _ _; rfl

theorem mixedTensorAct_mul (g₁ g₂ : M ≃ₗ[R] M) (T : MixedTensor R M a b) :
    mixedTensorAct (g₁ * g₂) T = mixedTensorAct g₁ (mixedTensorAct g₂ T) := by ext _ _; rfl
end MixedTensorAct
private theorem mixedTensorAct_smul_refl {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (c : Rˣ) (T : MixedTensor R M a b) :
    mixedTensorAct (c • LinearEquiv.refl R M) T = ((c : R) ^ ((a : ℤ) - (b : ℤ))) • T := by
  ext α v; simp only [mixedTensorAct_apply, smul_apply, smul_eq_mul]
  rw [show (fun k : Fin a ↦ (α k).comp (c • LinearEquiv.refl R M).toLinearMap) =
        fun k ↦ (c : R) • α k from funext fun k ↦ by ext x; simp,
      show (fun l : Fin b ↦ (c • LinearEquiv.refl R M).symm (v l)) =
        fun l ↦ ((c⁻¹ : Rˣ) : R) • v l from funext fun l ↦ by
        change (c⁻¹ • LinearEquiv.refl R M) (v l) = _; simp,
      MultilinearMap.map_smul_univ]
  simp only [smul_apply, MultilinearMap.map_smul_univ, smul_eq_mul, RingHom.id_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Units.val_inv_eq_inv_val, inv_pow,
    zpow_sub₀ c.ne_zero, zpow_natCast, div_eq_mul_inv]; ring

/-- Scalar extension of $\beta \in V_{\mathbb{Q}}^*$ to $V_{\mathbb{C}}^*$. -/
noncomputable def rationalDualToComplex (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    (β : Module.Dual ℚ Vℚ) : Module.Dual ℂ Vℂ :=
  (β.baseChange ℂ).comp (rationalToComplexLinearEquiv hℚ hℂ).symm.toLinearMap

@[simp, grind =] theorem rationalDualToComplex_apply_rat (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) (β : Module.Dual ℚ Vℚ) (v : Vℚ) :
    rationalDualToComplex hℚ hℂ β (rationalToComplexMap hℚ ιℂ v) = (β v : ℂ) := by
  rw [rationalDualToComplex, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ v, LinearEquiv.symm_apply_apply]; simp
section TensorComplexify
variable [Module.Free ℤ V] [Module.Finite ℤ V]
/-- Basis-independent complexification of `T : MixedTensor ℚ Vℚ a b`. -/
noncomputable def complexifyMixedTensor (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {a b : ℕ} (T : MixedTensor ℚ Vℚ a b) : MixedTensor ℂ Vℂ a b :=
  let bℤ := Module.Free.chooseBasis ℤ V
  let bℚ := hℚ.basis bℤ; let bℂ := hℂ.basis bℤ; let e := bℚ.dualBasis
  ∑ I : Fin a → _, ∑ J : Fin b → _,
    (LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      ((T (fun k ↦ e (I k)) (fun l ↦ bℚ (J l)) : ℂ) •
        (MultilinearMap.mkPiAlgebra ℂ (Fin b) ℂ).compLinearMap
          (fun l ↦ bℂ.coord (J l)))).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap
        (fun k ↦ Module.Dual.eval ℂ Vℂ (bℂ (I k))))

theorem complexifyMixedTensor_apply_rat (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {a b : ℕ} (T : MixedTensor ℚ Vℚ a b) (β : Fin a → Module.Dual ℚ Vℚ) (w : Fin b → Vℚ) :
    complexifyMixedTensor hℚ hℂ T
      (fun k ↦ rationalDualToComplex hℚ hℂ (β k)) (fun l ↦ rationalToComplexMap hℚ ιℂ (w l)) =
      (T β w : ℂ) := by
  let bℤ := Module.Free.chooseBasis ℤ V; let bℚ := hℚ.basis bℤ; let bℂ := hℂ.basis bℤ
  have hb (i) : bℂ i = rationalToComplexMap hℚ ιℂ (bℚ i) := by
    simp [bℂ, bℚ, basis_apply, rationalToComplexMap_apply_ι]
  have hw (l : Fin b) (j) :
      bℂ.repr (rationalToComplexMap hℚ ιℂ (w l)) j = (bℚ.repr (w l) j : ℂ) := by
    have hsum : rationalToComplexMap hℚ ιℂ (w l) = ∑ i, (bℚ.repr (w l) i : ℂ) • bℂ i := by
      conv_lhs => rw [← bℚ.sum_repr (w l)]
      rw [← rationalToComplexLinearEquiv_one_tmul hℚ hℂ, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ, map_smul,
        rationalToComplexLinearEquiv_one_tmul hℚ hℂ, hb]; rfl
    rw [hsum, map_sum, Finsupp.finsetSum_apply]; simp [bℂ.repr_self, Finsupp.single_apply]
  dsimp only [complexifyMixedTensor]
  simp only [sum_apply, LinearMap.compMultilinearMap_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Module.Dual.eval_apply, Module.Basis.coord_apply, smul_apply, smul_eq_mul]
  have hb0 : hℂ.basis (Module.Free.chooseBasis ℤ V) = bℂ := rfl
  have hq0 : hℚ.basis (Module.Free.chooseBasis ℤ V) = bℚ := rfl
  simp_rw [hb0, hq0, hb, rationalDualToComplex_apply_rat, hw,
    mul_left_comm (∏ k : Fin a, (β k _ : ℂ)), ← Rat.cast_prod, ← Rat.cast_mul, ← Rat.cast_sum]
  congr 1
  conv_rhs =>
    rw [show β = fun k ↦ ∑ i, (β k (bℚ i)) • bℚ.dualBasis i from funext fun k ↦ by
      ext x; rw [← bℚ.sum_repr x]; simp, MultilinearMap.map_sum_finset]
  simp only [sum_apply]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_apply, smul_eq_mul]
  conv_rhs => rw [show w = fun l ↦ ∑ j, (bℚ.repr (w l) j) • bℚ j from
    funext fun l ↦ (bℚ.sum_repr (w l)).symm, MultilinearMap.map_sum_finset]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]; simp only [RingHom.id_apply]; ring

theorem complexifyMixedTensor_unique (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {a b : ℕ} (T : MixedTensor ℚ Vℚ a b) (Φ : MixedTensor ℂ Vℂ a b)
    (hΦ : ∀ (β : Fin a → Module.Dual ℚ Vℚ) (w : Fin b → Vℚ),
      Φ (fun k ↦ rationalDualToComplex hℚ hℂ (β k)) (fun l ↦ rationalToComplexMap hℚ ιℂ (w l)) =
        (T β w : ℂ)) : Φ = complexifyMixedTensor hℚ hℂ T := by
  let bℤ := Module.Free.chooseBasis ℤ V; let bℚ := hℚ.basis bℤ; let bℂ := hℂ.basis bℤ
  have hb (j) : bℂ j = rationalToComplexMap hℚ ιℂ (bℚ j) := by
    simp [bℂ, bℚ, basis_apply, rationalToComplexMap_apply_ι]
  have hdual (i) : bℂ.dualBasis i = rationalDualToComplex hℚ hℂ (bℚ.dualBasis i) :=
    bℂ.ext fun j ↦ by
    rw [hb j, rationalDualToComplex_apply_rat, Module.Basis.dualBasis_apply_self,
      show bℂ.dualBasis i (rationalToComplexMap hℚ ιℂ (bℚ j)) = if j = i then 1 else 0 from by
        rw [← hb j, Module.Basis.dualBasis_apply_self]]; split_ifs <;> simp
  refine Module.Basis.ext_multilinear (fun _ ↦ bℂ.dualBasis) fun I ↦
    Module.Basis.ext_multilinear (fun _ ↦ bℂ) fun J ↦ ?_
  simp only [hdual, hb, hΦ, complexifyMixedTensor_apply_rat]

private theorem complexifyMixedTensor_smul (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {a b : ℕ} (q : ℚ) (T : MixedTensor ℚ Vℚ a b) :
    complexifyMixedTensor hℚ hℂ (q • T) = (q : ℂ) • complexifyMixedTensor hℚ hℂ T :=
  (complexifyMixedTensor_unique hℚ hℂ _ _ fun _ _ ↦ by simp [complexifyMixedTensor_apply_rat]).symm

/-- Weight-$0$ Hodge tensor predicate. -/
def IsWeightZeroHodgeTensor (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : TauCeti.Hodge.HodgeStructure hℂ n) {a b : ℕ} (T : MixedTensor ℚ Vℚ a b) : Prop :=
  ((a : ℤ) - (b : ℤ)) * n = 0 ∧
    ∀ z : ℂˣ, mixedTensorAct (hs.deligneTorusRep z) (complexifyMixedTensor hℚ hℂ T) =
      complexifyMixedTensor hℚ hℂ T

/-- Even-weight Hodge tensor predicate (fixed on the unit circle $S^1$). -/
def IsEvenWeightHodgeTensor (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : TauCeti.Hodge.HodgeStructure hℂ n) {a b : ℕ} (T : MixedTensor ℚ Vℚ a b) : Prop :=
  ∃ m : ℤ, ((a : ℤ) - (b : ℤ)) * n = 2 * m ∧ ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
    mixedTensorAct (hs.deligneTorusRep z) (complexifyMixedTensor hℚ hℂ T) =
      complexifyMixedTensor hℚ hℂ T

/-- Rational Hodge tensor subspace predicate ($h(z)$-stable complexification). -/
def IsHodgeTensorSubspace (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
    (hs : TauCeti.Hodge.HodgeStructure hℂ n) {a b : ℕ}
    (U : Submodule ℚ (MixedTensor ℚ Vℚ a b)) : Prop :=
  ∀ z : ℂˣ,
    (Submodule.span ℂ (complexifyMixedTensor hℚ hℂ '' (U : Set (MixedTensor ℚ Vℚ a b)))).map
      (mixedTensorActLinearMap (hs.deligneTorusRep z)) =
      Submodule.span ℂ (complexifyMixedTensor hℚ hℂ '' (U : Set (MixedTensor ℚ Vℚ a b)))

/-- Tannakian rational **Mumford–Tate group** $\mathrm{MT}(H)(\mathbb{Q})$. -/
noncomputable def rationalMumfordTateGroup (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : TauCeti.Hodge.HodgeStructure hℂ n) : Subgroup (Vℚ ≃ₗ[ℚ] Vℚ) where
  carrier := {g | (∀ (a b : ℕ) (U : Submodule ℚ (MixedTensor ℚ Vℚ a b)),
      IsHodgeTensorSubspace hℚ hs U → U.map (mixedTensorActLinearMap g) = U) ∧
    (∀ (a b : ℕ) (T : MixedTensor ℚ Vℚ a b), IsWeightZeroHodgeTensor hℚ hs T →
      mixedTensorAct g T = T)}
  one_mem' := ⟨fun _ _ U _ ↦ by ext T; simp, fun _ _ T _ ↦ mixedTensorAct_one T⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨fun a b U hU ↦ by
      rw [show mixedTensorActLinearMap (g₁ * g₂) (a := a) (b := b) =
        (mixedTensorActLinearMap g₁).comp (mixedTensorActLinearMap g₂) from
        LinearMap.ext (mixedTensorAct_mul g₁ g₂), Submodule.map_comp, hg₂.1 _ _ U hU,
        hg₁.1 _ _ U hU],
    fun a b T hT ↦ by rw [mixedTensorAct_mul, hg₂.2 a b T hT, hg₁.2 a b T hT]⟩
  inv_mem' {g} hg := ⟨fun a b U hU ↦ by
      conv_lhs => rw [← hg.1 a b U hU]
      rw [← Submodule.map_comp,
        show (mixedTensorActLinearMap g⁻¹ (a := a) (b := b)).comp (mixedTensorActLinearMap g) =
          LinearMap.id from LinearMap.ext fun T ↦ by
          change mixedTensorAct g⁻¹ (mixedTensorAct g T) = T; simp [← mixedTensorAct_mul],
        Submodule.map_id],
    fun a b T hT ↦ by
      simpa [← mixedTensorAct_mul] using (congrArg (mixedTensorAct g⁻¹) (hg.2 a b T hT)).symm⟩

theorem mem_rationalMumfordTateGroup_iff (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : TauCeti.Hodge.HodgeStructure hℂ n) (g : Vℚ ≃ₗ[ℚ] Vℚ) :
    g ∈ rationalMumfordTateGroup hℚ hℂ hs ↔
      (∀ (a b : ℕ) (U : Submodule ℚ (MixedTensor ℚ Vℚ a b)),
        IsHodgeTensorSubspace hℚ hs U → U.map (mixedTensorActLinearMap g) = U) ∧
      (∀ (a b : ℕ) (T : MixedTensor ℚ Vℚ a b),
        IsWeightZeroHodgeTensor hℚ hs T → mixedTensorAct g T = T) := Iff.rfl

/-- Tannakian rational **Hodge group** $\mathrm{Hg}(H)(\mathbb{Q})$. -/
noncomputable def rationalHodgeGroup (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n : ℤ} (hs : TauCeti.Hodge.HodgeStructure hℂ n) : Subgroup (Vℚ ≃ₗ[ℚ] Vℚ) where
  carrier := {g | g ∈ rationalMumfordTateGroup hℚ hℂ hs ∧
    ∀ (a b : ℕ) (T : MixedTensor ℚ Vℚ a b), IsEvenWeightHodgeTensor hℚ hs T →
      mixedTensorAct g T = T}
  one_mem' := ⟨one_mem _, fun _ _ T _ ↦ mixedTensorAct_one T⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨mul_mem hg₁.1 hg₂.1, fun a b T hT ↦ by
    rw [mixedTensorAct_mul, hg₂.2 a b T hT, hg₁.2 a b T hT]⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun a b T hT ↦ by
    simpa [← mixedTensorAct_mul] using (congrArg (mixedTensorAct g⁻¹) (hg.2 a b T hT)).symm⟩

theorem rationalHodgeGroup_le_rationalMumfordTateGroup (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n : ℤ} (hs : TauCeti.Hodge.HodgeStructure hℂ n) :
    rationalHodgeGroup hℚ hℂ hs ≤ rationalMumfordTateGroup hℚ hℂ hs := fun _ hg ↦ hg.1

/-- $w_{\mathbb{Q}}(q) \in \mathrm{MT}(H)(\mathbb{Q})$. -/
theorem rationalWeightCochar_mem_rationalMumfordTateGroup {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (D : PolarizedDeligneRep hℚ hℂ n) (q : ℚˣ) :
    D.rationalWeightCochar q ∈ rationalMumfordTateGroup hℚ hℂ D.hs := by
  have hw : D.rationalWeightCochar q = (q ^ (-n)) • LinearEquiv.refl ℚ Vℚ := by
    ext x; simp [Units.val_zpow_eq_zpow_val]
  refine ⟨fun a b U _ ↦ ?_, fun a b T hT ↦ ?_⟩
  · rw [show mixedTensorActLinearMap (D.rationalWeightCochar q) (a := a) (b := b) =
      (((q ^ (-n) : ℚˣ) : ℚ) ^ ((a : ℤ) - (b : ℤ))) • LinearMap.id from
      LinearMap.ext fun T ↦ by simp [hw, mixedTensorAct_smul_refl],
      Submodule.map_smul _ U _ (zpow_ne_zero _ (Units.ne_zero _)), Submodule.map_id]
  · rw [hw, mixedTensorAct_smul_refl, Units.val_zpow_eq_zpow_val, ← zpow_mul,
      show (-n) * ((a : ℤ) - (b : ℤ)) = -(((a : ℤ) - (b : ℤ)) * n) by ring,
      hT.1, neg_zero, zpow_zero, one_smul]

private def vecLM {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] MixedTensor R M 1 0 where
  toFun v :=
    { toFun := fun α ↦ MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ M) (α 0 v)
      map_update_add' := fun _ k _ _ ↦ (by fin_cases k; ext u; simp)
      map_update_smul' := fun _ k _ _ ↦ (by fin_cases k; ext u; simp) }
  map_add' _ _ := (by ext α u; simp); map_smul' _ _ := (by ext α u; simp)

private theorem mixedTensorAct_vecLM {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (γ : M ≃ₗ[R] M) (v : M) : mixedTensorAct γ (vecLM v) = vecLM (γ v) := by
  ext α u; simp [vecLM]

/-- Every $g \in \mathrm{MT}(H)(\mathbb{Q})$ stabilizes every rational Hodge substructure $W$. -/
theorem rationalMumfordTateGroup_stabilizes_substructure {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : TauCeti.Hodge.HodgeStructure hℂ n}
    {g : Vℚ ≃ₗ[ℚ] Vℚ} (hg : g ∈ rationalMumfordTateGroup hℚ hℂ hs)
    (W : TauCeti.Hodge.RationalHodgeSubstructure hℚ hs) : W.WQ.map g.toLinearMap = W.WQ := by
  let U := W.WQ.map (vecLM (R := ℚ) (M := Vℚ))
  have hcomp (v : Vℚ) : complexifyMixedTensor hℚ hℂ (vecLM v) =
      vecLM (rationalToComplexMap hℚ ιℂ v) :=
    (complexifyMixedTensor_unique hℚ hℂ _ _ fun _ _ ↦ by simp [vecLM]).symm
  have hspan : Submodule.span ℂ (complexifyMixedTensor hℚ hℂ '' (U : Set _)) =
      W.WC.map (vecLM (R := ℂ) (M := Vℂ)) := by
    rw [W.WC_def, rationalToComplexSubmodule_eq_span, Submodule.map_span]
    simp_rw [rationalToComplexLinearEquiv_one_tmul]; congr 1; ext _; simp [U, hcomp]
  have hU : IsHodgeTensorSubspace hℚ hs U := fun z ↦ by
    rw [hspan, ← Submodule.map_comp, show (mixedTensorActLinearMap (hs.deligneTorusRep z)).comp
      vecLM = vecLM.comp (hs.deligneTorusRep z).toLinearMap from
      LinearMap.ext fun v ↦ mixedTensorAct_vecLM (hs.deligneTorusRep z) v, Submodule.map_comp]
    have hWst (z' : ℂˣ) : W.WC.map (hs.deligneTorusRep z').toLinearMap ≤ W.WC := by
      conv_lhs => rw [W.WC_eq_iSup_inf_piece, Submodule.map_iSup]
      refine iSup_le fun p _ ⟨x, ⟨hxW, hxp⟩, hxeq⟩ ↦ ?_
      rw [← hxeq, LinearEquiv.coe_toLinearMap, hs.deligneTorusRep_apply_of_mem z' hxp]
      exact W.WC.smul_mem _ hxW
    congr 1; exact le_antisymm (hWst z) fun x hx ↦ ⟨hs.deligneTorusRep z⁻¹ x, hWst z⁻¹ ⟨x, hx, rfl⟩,
      by change (hs.deligneTorusRep z * hs.deligneTorusRep z⁻¹) x = x
         rw [← map_mul, mul_inv_cancel, map_one]; rfl⟩
  have hUg := ((mem_rationalMumfordTateGroup_iff hℚ hℂ hs g).mp hg).1 1 0 U hU
  have hemb : Function.Injective (vecLM (R := ℚ) (M := Vℚ)) := fun x y hxy ↦
    (hℚ.basis (Module.Free.chooseBasis ℤ V)).ext_elem fun i ↦ by
      simpa [vecLM, Module.Basis.dualBasis_apply_self] using congrArg
        (fun T : MixedTensor ℚ Vℚ 1 0 ↦
          T (fun _ ↦ (hℚ.basis (Module.Free.chooseBasis ℤ V)).dualBasis i) Fin.elim0) hxy
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ : vecLM (g w) ∈ U :=
      hUg ▸ ⟨vecLM w, ⟨w, hw, rfl⟩, mixedTensorAct_vecLM g w⟩
    exact (hemb hu_eq) ▸ hu
  · obtain ⟨_, ⟨w, hw, rfl⟩, hgw⟩ : vecLM v ∈ U.map (mixedTensorActLinearMap g) :=
      hUg.symm ▸ (⟨v, hv, rfl⟩ : vecLM v ∈ U)
    exact ⟨w, hw, hemb ((mixedTensorAct_vecLM g w).symm.trans hgw)⟩

private def endToMixedTensor {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) : MixedTensor R M 1 1 where
  toFun α := { toFun := fun v ↦ α 0 (f (v 0)), map_update_add' := fun _ l _ _ ↦ by fin_cases l; simp
               map_update_smul' := fun _ l _ _ ↦ by fin_cases l; simp }
  map_update_add' := fun _ k _ _ ↦ (by fin_cases k; ext v; simp)
  map_update_smul' := fun _ k _ _ ↦ (by fin_cases k; ext v; simp)

private theorem mixedTensorAct_end {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (γ : M ≃ₗ[R] M) (h : M →ₗ[R] M) :
    mixedTensorAct γ (endToMixedTensor h) =
      endToMixedTensor (γ.toLinearMap ∘ₗ h ∘ₗ γ.symm.toLinearMap) := by
  ext α v; simp [endToMixedTensor]

/-- Every $g \in \mathrm{MT}(H)(\mathbb{Q})$ commutes with every rational Hodge endomorphism $f$. -/
theorem rationalMumfordTateGroup_commutes_of_isHodgeMorphism {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {hs : TauCeti.Hodge.HodgeStructure hℂ n}
    {g : Vℚ ≃ₗ[ℚ] Vℚ} (hg : g ∈ rationalMumfordTateGroup hℚ hℂ hs)
    {f : Vℚ →ₗ[ℚ] Vℚ} (hf : hs.IsMorphism hs (rationalMapToComplex hℚ hℂ hℚ hℂ f)) :
    g.toLinearMap ∘ₗ f = f ∘ₗ g.toLinearMap := by
  have hTf : IsWeightZeroHodgeTensor hℚ hs (endToMixedTensor f) := ⟨by simp, fun z ↦ by
    rw [(complexifyMixedTensor_unique hℚ hℂ _
      (endToMixedTensor (rationalMapToComplex hℚ hℂ hℚ hℂ f))
      fun _ _ ↦ by simp [endToMixedTensor, rationalMapToComplex_rationalToComplexMap]).symm,
      mixedTensorAct_end]
    congr 1; ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hf.commutes_deligneTorusRep z ((hs.deligneTorusRep z).symm x),
      LinearEquiv.apply_symm_apply]⟩
  have hfix := ((mem_rationalMumfordTateGroup_iff hℚ hℂ hs g).mp hg).2 1 1 _ hTf
  rw [mixedTensorAct_end] at hfix; let bℚ := hℚ.basis (Module.Free.chooseBasis ℤ V)
  ext x; refine bℚ.ext_elem fun i ↦ ?_
  simpa [endToMixedTensor, Module.Basis.dualBasis_apply_self] using
    congrArg (fun T : MixedTensor ℚ Vℚ 1 1 ↦ T (fun _ ↦ bℚ.dualBasis i) (fun _ ↦ g x)) hfix

private def bilinToMixedTensor {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) : MixedTensor R M 0 2 where
  toFun _ := { toFun := fun v ↦ B (v 0) (v 1), map_update_add' := fun _ l _ _ ↦
    (by fin_cases l <;> simp), map_update_smul' := fun _ l _ _ ↦ (by fin_cases l <;> simp) }
  map_update_add' _ k := Fin.elim0 k; map_update_smul' _ k := Fin.elim0 k

omit [Module.Free ℤ V] [Module.Finite ℤ V] in
theorem PolarizedDeligneRep.Q_deligneTorusRep {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (D : PolarizedDeligneRep hℚ hℂ n) (z : ℂˣ) (x y : Vℂ) :
    D.Q (D.hs.deligneTorusRep z x) (D.hs.deligneTorusRep z y) =
      ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ n * D.Q x y := by
  refine D.hs.piece_induction_on
    (motive := fun u ↦ D.Q (D.hs.deligneTorusRep z u) (D.hs.deligneTorusRep z y) =
      ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ n * D.Q u y) x (fun p u hu ↦ ?_)
    (fun _ _ hu₁ hu₂ ↦ by simp only [map_add, LinearMap.add_apply, hu₁, hu₂, mul_add])
  refine D.hs.piece_induction_on
    (motive := fun w ↦ D.Q (D.hs.deligneTorusRep z u) (D.hs.deligneTorusRep z w) =
      ((z : ℂ) * starRingEnd ℂ (z : ℂ)) ^ n * D.Q u w) y (fun q w hw ↦ ?_)
    (fun _ _ hw₁ hw₂ ↦ by simp only [map_add, hw₁, hw₂, mul_add])
  rw [D.hs.deligneTorusRep_apply_of_mem z hu, D.hs.deligneTorusRep_apply_of_mem z hw]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hpq : p + q = n
  · have hcz : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr z.ne_zero
    rw [mul_zpow, show (z : ℂ) ^ n = (z : ℂ) ^ p * (z : ℂ) ^ q by rw [← zpow_add₀ z.ne_zero, hpq],
      show (starRingEnd ℂ (z : ℂ)) ^ n = (starRingEnd ℂ (z : ℂ)) ^ (n - p) *
        (starRingEnd ℂ (z : ℂ)) ^ (n - q) by rw [← zpow_add₀ hcz]; congr 1; omega]; ring
  · simp only [PolarizedDeligneRep.Q, D.pol.isRatPolarization.orthogonal_piece hpq hu hw, mul_zero]

private theorem mixedTensorAct_deligneTorusRep_bilin {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (D : PolarizedDeligneRep hℚ hℂ n) (z : ℂˣ) :
    mixedTensorAct (D.hs.deligneTorusRep z)
        (complexifyMixedTensor hℚ hℂ (bilinToMixedTensor D.pol.S)) =
      (((z⁻¹ : ℂˣ) : ℂ) * starRingEnd ℂ ((z⁻¹ : ℂˣ) : ℂ)) ^ n •
        complexifyMixedTensor hℚ hℂ (bilinToMixedTensor D.pol.S) := by
  rw [(complexifyMixedTensor_unique hℚ hℂ _ (bilinToMixedTensor D.Q) fun _ _ ↦ by
    simp [bilinToMixedTensor, PolarizedDeligneRep.Q,
      ratBilinFormToComplex_apply_rationalToComplexMap]).symm]
  ext α v; simp only [mixedTensorAct_apply, bilinToMixedTensor, MultilinearMap.coe_mk, smul_apply,
    smul_eq_mul]
  rw [show (D.hs.deligneTorusRep z).symm = D.hs.deligneTorusRep z⁻¹ from
    (D.hs.deligneTorusRep.map_inv z).symm]; exact D.Q_deligneTorusRep z⁻¹ (v 0) (v 1)

/-- Every $g \in \mathrm{Hg}(H)(\mathbb{Q})$ preserves `D.pol.S`. -/
theorem rationalHodgeGroup_le_isometryGroup {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (D : PolarizedDeligneRep hℚ hℂ n) :
    rationalHodgeGroup hℚ hℂ D.hs ≤ D.pol.S.isometryGroup := by
  intro g hg
  have hfix := hg.2 0 2 (bilinToMixedTensor D.pol.S) ⟨-n, by ring, fun z hz ↦ by
    rw [mixedTensorAct_deligneTorusRep_bilin,
      show ((z⁻¹ : ℂˣ) : ℂ) * starRingEnd ℂ ((z⁻¹ : ℂˣ) : ℂ) = 1 by
        rw [Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv, Complex.mul_conj', hz]; norm_num,
      one_zpow, one_smul]⟩
  rw [LinearMap.BilinForm.mem_isometryGroup_iff]; intro x y
  simpa [mixedTensorAct_apply, bilinToMixedTensor] using
    (congrArg (fun T : MixedTensor ℚ Vℚ 0 2 ↦ T Fin.elim0 ![g x, g y]) hfix).symm

/-- Every $g \in \mathrm{MT}(H)(\mathbb{Q})$ scales `D.pol.S` by a nonzero rational scalar. -/
theorem rationalMumfordTateGroup_similitude {hℚ : IsBaseChange ℚ ιℚ}
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} (D : PolarizedDeligneRep hℚ hℂ n)
    {g : Vℚ ≃ₗ[ℚ] Vℚ} (hg : g ∈ rationalMumfordTateGroup hℚ hℂ D.hs) :
    ∃ c : ℚˣ, ∀ x y : Vℚ, D.pol.S (g x) (g y) = (c : ℚ) * D.pol.S x y := by
  let T₀ := bilinToMixedTensor D.pol.S; let U := Submodule.span ℚ {T₀}
  have hU : IsHodgeTensorSubspace hℚ D.hs U := fun z ↦ by
    have hsp : Submodule.span ℂ (complexifyMixedTensor hℚ hℂ '' (U : Set _)) =
        Submodule.span ℂ {complexifyMixedTensor hℚ hℂ T₀} := by
      refine le_antisymm (Submodule.span_le.mpr ?_)
        (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨T₀, Submodule.subset_span rfl, rfl⟩))
      rintro _ ⟨T, hTU, rfl⟩; rcases Submodule.mem_span_singleton.mp hTU with ⟨q, rfl⟩
      rw [complexifyMixedTensor_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [hsp, Submodule.map_span, Set.image_singleton, mixedTensorActLinearMap_apply,
      mixedTensorAct_deligneTorusRep_bilin]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (zpow_ne_zero _ (mul_ne_zero
      (Units.ne_zero _) ((map_ne_zero (starRingEnd ℂ)).mpr (Units.ne_zero _))))) _
  have hUg := ((mem_rationalMumfordTateGroup_iff hℚ hℂ D.hs g⁻¹).mp (inv_mem hg)).1 0 2 U hU
  rcases Submodule.mem_span_singleton.mp
      (hUg ▸ ⟨T₀, Submodule.subset_span rfl, rfl⟩ : mixedTensorAct g⁻¹ T₀ ∈ U) with ⟨q, hq⟩
  have hgs (w : Vℚ) : (g⁻¹).symm w = g w := rfl
  by_cases hq0 : q = 0
  · subst hq0; rw [zero_smul] at hq
    have hS0 : D.pol.S = 0 := by
      ext x y; simpa [mixedTensorAct_apply, bilinToMixedTensor, T₀, hgs] using
        (congrArg (fun T : MixedTensor ℚ Vℚ 0 2 ↦ T Fin.elim0 ![g.symm x, g.symm y]) hq).symm
    exact ⟨1, fun x y ↦ by simp [hS0]⟩
  · refine ⟨Units.mk0 q hq0, fun x y ↦ ?_⟩
    simpa [mixedTensorAct_apply, bilinToMixedTensor, T₀, hgs, Units.val_mk0] using
      (congrArg (fun T : MixedTensor ℚ Vℚ 0 2 ↦ T Fin.elim0 ![x, y]) hq).symm
end TensorComplexify
end MumfordTateTannakian

/-! ### 5. Reflex-Field Galois Stabilizer for $\mu$-Conjugacy Classes -/

section ReflexFieldStabilizer
section GalActions
variable {L : Type*} [Field L] [Algebra ℚ L] (Vℚ : Type*) [AddCommGroup Vℚ] [Module ℚ Vℚ]
/-- Semilinear Galois action $\sigma \otimes \mathrm{id}$. -/
noncomputable def galSemilinear (σ : L ≃ₐ[ℚ] L) : (L ⊗[ℚ] Vℚ) ≃ₗ[ℚ] (L ⊗[ℚ] Vℚ) :=
  TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl ℚ Vℚ)

@[simp, grind =] theorem galSemilinear_tmul (σ : L ≃ₐ[ℚ] L) (c : L) (v : Vℚ) :
    galSemilinear Vℚ σ (c ⊗ₜ[ℚ] v) = σ c ⊗ₜ[ℚ] v := by rw [galSemilinear]; rfl

@[simp, grind =] theorem galSemilinear_symm_tmul (σ : L ≃ₐ[ℚ] L) (c : L) (v : Vℚ) :
    (galSemilinear Vℚ σ).symm (c ⊗ₜ[ℚ] v) = σ.symm c ⊗ₜ[ℚ] v := by rw [galSemilinear]; rfl

theorem galSemilinear_smul (σ : L ≃ₐ[ℚ] L) (c : L) (u : L ⊗[ℚ] Vℚ) :
    galSemilinear Vℚ σ (c • u) = σ c • galSemilinear Vℚ σ u := by
  induction u using TensorProduct.inductionOn with
  | tmul a v => change galSemilinear Vℚ σ ((c * a) ⊗ₜ[ℚ] v) = _; simp [map_mul]; rfl
  | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

theorem galSemilinear_symm_smul (σ : L ≃ₐ[ℚ] L) (c : L) (u : L ⊗[ℚ] Vℚ) :
    (galSemilinear Vℚ σ).symm (c • u) = σ.symm c • (galSemilinear Vℚ σ).symm u :=
  (galSemilinear Vℚ σ).injective <| by simp [galSemilinear_smul]

private theorem galSemilinear_mul (σ₁ σ₂ : L ≃ₐ[ℚ] L) (u : L ⊗[ℚ] Vℚ) :
    galSemilinear Vℚ (σ₁ * σ₂) u = galSemilinear Vℚ σ₁ (galSemilinear Vℚ σ₂ u) := by
  induction u using TensorProduct.inductionOn <;> simp [*]

private theorem galSemilinear_one (u : L ⊗[ℚ] Vℚ) : galSemilinear Vℚ 1 u = u := by
  induction u using TensorProduct.inductionOn <;> simp [*]

/-- Galois conjugation action on $\mathrm{GL}_L(L \otimes_{\mathbb{Q}} V_{\mathbb{Q}})$. -/
noncomputable def galActGL (σ : L ≃ₐ[ℚ] L)
    (g : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)) : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ) where
  toFun u := galSemilinear Vℚ σ (g ((galSemilinear Vℚ σ).symm u))
  invFun u := galSemilinear Vℚ σ (g.symm ((galSemilinear Vℚ σ).symm u))
  left_inv _ := (by simp); right_inv _ := (by simp); map_add' _ _ := (by simp)
  map_smul' c u := by
    rw [galSemilinear_symm_smul, map_smul, galSemilinear_smul, AlgEquiv.apply_symm_apply]; rfl

@[simp, grind =] theorem galActGL_apply (σ : L ≃ₐ[ℚ] L)
    (g : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)) (u : L ⊗[ℚ] Vℚ) :
    galActGL Vℚ σ g u = galSemilinear Vℚ σ (g ((galSemilinear Vℚ σ).symm u)) := by
  rw [galActGL]; rfl

@[simp] theorem galActGL_one (g : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)) : galActGL Vℚ 1 g = g := by
  ext u; rw [galActGL_apply,
    (galSemilinear Vℚ 1).symm_apply_eq.mpr (galSemilinear_one Vℚ u).symm, galSemilinear_one]

/-- Galois stability predicate for a subgroup of `GL_L(L ⊗[ℚ] Vℚ)`. -/
@[expose] def IsGalStableGroup (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) : Prop :=
  ∀ (σ : L ≃ₐ[ℚ] L) (g : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)), g ∈ G → galActGL Vℚ σ g ∈ G

/-- Galois twist $\sigma(\mu)(t) = \sigma(\mu(\sigma^{-1}(t)))$ of an algebraic cocharacter. -/
noncomputable def cocharGalAct (σ : L ≃ₐ[ℚ] L) (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)) where
  toFun t := galActGL Vℚ σ (μ (Units.map σ.symm.toAlgHom.toMonoidHom t))
  map_one' := (by ext u; simp); map_mul' _ _ := (by rw [map_mul, map_mul]; ext u; simp)

@[simp, grind =] theorem cocharGalAct_apply (σ : L ≃ₐ[ℚ] L)
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (t : Lˣ) :
    cocharGalAct Vℚ σ μ t = galActGL Vℚ σ (μ (Units.map σ.symm.toAlgHom.toMonoidHom t)) := by
  rw [cocharGalAct]; rfl

@[simp] theorem cocharGalAct_one (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    cocharGalAct Vℚ 1 μ = μ := by
  ext t u; rw [cocharGalAct_apply, show Units.map (1 : L ≃ₐ[ℚ] L).symm.toAlgHom.toMonoidHom t = t
    from Units.ext rfl, galActGL_one]

theorem cocharGalAct_mul (σ₁ σ₂ : L ≃ₐ[ℚ] L) (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    cocharGalAct Vℚ (σ₁ * σ₂) μ = cocharGalAct Vℚ σ₁ (cocharGalAct Vℚ σ₂ μ) := by
  ext t u; simp only [cocharGalAct_apply, galActGL_apply, galSemilinear_mul]
  rw [show Units.map (σ₁ * σ₂).symm.toAlgHom.toMonoidHom t =
      Units.map σ₂.symm.toAlgHom.toMonoidHom (Units.map σ₁.symm.toAlgHom.toMonoidHom t) from
      Units.ext rfl,
    show (galSemilinear Vℚ (σ₁ * σ₂)).symm u =
      (galSemilinear Vℚ σ₂).symm ((galSemilinear Vℚ σ₁).symm u) from
      (galSemilinear Vℚ (σ₁ * σ₂)).symm_apply_eq.mpr
        (by rw [galSemilinear_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])]
end GalActions

section CocharConj
variable {L : Type*} [Field L] [Algebra ℚ L] {Vℚ : Type*} [AddCommGroup Vℚ] [Module ℚ Vℚ]
/-- $G$-conjugacy relation on cocharacters. -/
def CocharConjugate (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)))
    (μ₁ μ₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) : Prop :=
  ∃ g ∈ G, ∀ t : Lˣ, g * μ₁ t * g⁻¹ = μ₂ t

theorem cocharConjugate_refl (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)))
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    CocharConjugate G μ μ := ⟨1, one_mem G, fun _ ↦ by simp⟩

theorem CocharConjugate.symm {G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    {μ₁ μ₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    (h : CocharConjugate G μ₁ μ₂) : CocharConjugate G μ₂ μ₁ :=
  let ⟨g, hg, hc⟩ := h; ⟨g⁻¹, inv_mem hg, fun t ↦ by rw [← hc t]; group⟩

theorem CocharConjugate.trans {G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    {μ₁ μ₂ μ₃ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    (h₁ : CocharConjugate G μ₁ μ₂) (h₂ : CocharConjugate G μ₂ μ₃) : CocharConjugate G μ₁ μ₃ :=
  let ⟨g₁, hg₁, hc₁⟩ := h₁; let ⟨g₂, hg₂, hc₂⟩ := h₂
  ⟨g₂ * g₁, mul_mem hg₂ hg₁, fun t ↦ by rw [← hc₂ t, ← hc₁ t]; group⟩

theorem CocharConjugate.galAct {G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    (hG : IsGalStableGroup Vℚ G) (σ : L ≃ₐ[ℚ] L)
    {μ₁ μ₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))} (h : CocharConjugate G μ₁ μ₂) :
    CocharConjugate G (cocharGalAct Vℚ σ μ₁) (cocharGalAct Vℚ σ μ₂) := by
  rcases h with ⟨g, hg, hc⟩; refine ⟨galActGL Vℚ σ g, hG σ g hg, fun t ↦ ?_⟩
  ext u; simpa [cocharGalAct_apply, galActGL] using congrArg
    (fun e : _ ≃ₗ[L] _ ↦ galSemilinear Vℚ σ (e ((galSemilinear Vℚ σ).symm u)))
    (hc (Units.map σ.symm.toAlgHom.toMonoidHom t))

/-- Galois stabilizer $\{\sigma \mid \sigma(\mu) \sim_G \mu\}$ and reflex field $E(G, [\mu])$. -/
def cocharConjugacyStabilizer (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)))
    (hG : IsGalStableGroup Vℚ G) (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {σ | CocharConjugate G μ (cocharGalAct Vℚ σ μ)}
  one_mem' := (by simpa using cocharConjugate_refl G μ)
  mul_mem' {σ₁ σ₂} h₁ h₂ := (by
    change CocharConjugate G μ (cocharGalAct Vℚ (σ₁ * σ₂) μ)
    rw [cocharGalAct_mul]; exact h₁.trans (h₂.galAct hG σ₁))
  inv_mem' {σ} hσ := (by
    have h1 := hσ.symm.galAct hG σ⁻¹
    rwa [← cocharGalAct_mul, inv_mul_cancel, cocharGalAct_one] at h1)

@[simp, grind =] theorem mem_cocharConjugacyStabilizer_iff
    (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (hG : IsGalStableGroup Vℚ G)
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (σ : L ≃ₐ[ℚ] L) :
    σ ∈ cocharConjugacyStabilizer G hG μ ↔ CocharConjugate G μ (cocharGalAct Vℚ σ μ) := Iff.rfl

/-- Reflex field $E(G, [\mu]) = L^{\mathrm{Stab}(G, [\mu])}$ for a cocharacter conjugacy class. -/
@[expose] def cocharReflexField (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)))
    (hG : IsGalStableGroup Vℚ G) (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) :
    IntermediateField ℚ L := IntermediateField.fixedField (cocharConjugacyStabilizer G hG μ)
end CocharConj
/-- Weight-$p$ eigenspace of an algebraic cocharacter $\mu$. -/
def algCocharWeightSpace {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    (μ : Lˣ →* (W ≃ₗ[L] W)) (p : ℤ) : Submodule L W where
  carrier := {x | ∀ t : Lˣ, μ t x = (t : L) ^ p • x}
  add_mem' {_ _} hx hy t := (by rw [map_add, hx t, hy t, smul_add])
  zero_mem' _ := (by simp); smul_mem' _ {_} hx t := (by rw [map_smul, hx t, smul_comm])

@[simp, grind =] theorem mem_algCocharWeightSpace_iff {L W : Type*} [Field L] [AddCommGroup W]
    [Module L W] (μ : Lˣ →* (W ≃ₗ[L] W)) (p : ℤ) (x : W) :
    x ∈ algCocharWeightSpace μ p ↔ ∀ t : Lˣ, μ t x = (t : L) ^ p • x := Iff.rfl

private theorem finrank_eq_of_semilinear {L M₁ M₂ : Type*} [Field L]
    [AddCommGroup M₁] [Module L M₁] [FiniteDimensional L M₁] [AddCommGroup M₂] [Module L M₂]
    (σ : L ≃+* L) (e : M₁ ≃+ M₂) (hsmul : ∀ (c : L) (x : M₁), e (c • x) = σ c • e x) :
    Module.finrank L M₁ = Module.finrank L M₂ := by classical
  let b := Module.Basis.ofVectorSpace L M₁
  let _ := FiniteDimensional.fintypeBasisIndex b
  have hli : LinearIndependent L (fun i ↦ e (b i)) := linearIndependent_iff'.mpr fun s g h i hi ↦
    σ.symm.injective (by
      simpa using linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ σ.symm (g j))
        (e.injective (by simp [map_sum, hsmul, h])) i hi)
  have hsp : ⊤ ≤ Submodule.span L (Set.range fun i ↦ e (b i)) := fun y _ ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y; rw [← b.sum_equivFun x, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)]

private theorem galSemilinear_mem_weightSpace {L : Type*} [Field L] [Algebra ℚ L]
    (Vℚ : Type*) [AddCommGroup Vℚ] [Module ℚ Vℚ] (σ : L ≃ₐ[ℚ] L)
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (p : ℤ) (x : L ⊗[ℚ] Vℚ) :
    x ∈ algCocharWeightSpace μ p ↔
      galSemilinear Vℚ σ x ∈ algCocharWeightSpace (cocharGalAct Vℚ σ μ) p := by
  refine ⟨fun hx t ↦ ?_, fun hy t ↦ ?_⟩
  · rw [cocharGalAct_apply, galActGL_apply, LinearEquiv.symm_apply_apply, hx,
      galSemilinear_smul, map_zpow₀]; simp
  · have h1 := hy (Units.map σ.toAlgHom.toMonoidHom t)
    rw [cocharGalAct_apply, galActGL_apply, show Units.map σ.symm.toAlgHom.toMonoidHom
      (Units.map σ.toAlgHom.toMonoidHom t) = t from Units.ext (by simp)] at h1
    simpa [galSemilinear_symm_smul, map_zpow₀] using congrArg (galSemilinear Vℚ σ).symm h1

private noncomputable def galWeightEquiv {L : Type*} [Field L] [Algebra ℚ L]
    (Vℚ : Type*) [AddCommGroup Vℚ] [Module ℚ Vℚ] (σ : L ≃ₐ[ℚ] L)
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (p : ℤ) :
    algCocharWeightSpace μ p ≃+ algCocharWeightSpace (cocharGalAct Vℚ σ μ) p where
  toFun x := ⟨galSemilinear Vℚ σ x.1, (galSemilinear_mem_weightSpace Vℚ σ μ p x.1).mp x.2⟩
  invFun y := ⟨(galSemilinear Vℚ σ).symm y.1,
    (galSemilinear_mem_weightSpace Vℚ σ μ p _).mpr (by simp)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem finrank_algCocharWeightSpace_galAct {L : Type*} [Field L] [Algebra ℚ L]
    (Vℚ : Type*) [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ] (σ : L ≃ₐ[ℚ] L)
    (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (p : ℤ) :
    Module.finrank L (algCocharWeightSpace (cocharGalAct Vℚ σ μ) p) =
      Module.finrank L (algCocharWeightSpace μ p) := by
  have _ : FiniteDimensional L (L ⊗[ℚ] Vℚ) :=
    Module.Finite.of_basis ((Module.Basis.ofVectorSpace ℚ Vℚ).baseChange L)
  have _ : FiniteDimensional L (algCocharWeightSpace μ p) :=
    FiniteDimensional.finiteDimensional_submodule _
  exact (finrank_eq_of_semilinear (M₁ := algCocharWeightSpace μ p)
    (M₂ := algCocharWeightSpace (cocharGalAct Vℚ σ μ) p) σ.toRingEquiv
    (galWeightEquiv Vℚ σ μ p)
    fun c (x : algCocharWeightSpace μ p) ↦ Subtype.ext (galSemilinear_smul Vℚ σ c x.1)).symm

theorem cocharConjugate_top_iff_finrank_eq {L : Type*} [Field L] [Algebra ℚ L]
    {Vℚ : Type*} [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ]
    {μ₁ μ₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    (h₁ : DirectSum.IsInternal (algCocharWeightSpace μ₁))
    (h₂ : DirectSum.IsInternal (algCocharWeightSpace μ₂)) :
    CocharConjugate ⊤ μ₁ μ₂ ↔
      ∀ p : ℤ, Module.finrank L (algCocharWeightSpace μ₁ p) =
        Module.finrank L (algCocharWeightSpace μ₂ p) := by
  refine ⟨?_, fun hdim ↦ ?_⟩
  · rintro ⟨g, -, hconj⟩ p
    have hmap {ν₁ ν₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
        (h : (L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)) (hc : ∀ t, h * ν₁ t * h⁻¹ = ν₂ t)
        {x : L ⊗[ℚ] Vℚ} (hx : x ∈ algCocharWeightSpace ν₁ p) :
        h x ∈ algCocharWeightSpace ν₂ p := fun t ↦ by
      have hgt := congrArg (fun e : _ ≃ₗ[L] _ ↦ e (h x)) (hc t)
      simp only [mul_apply_eq_comp] at hgt; change h ((ν₁ t) (h.symm (h x))) = ν₂ t (h x) at hgt
      rw [h.symm_apply_apply] at hgt; rw [← hgt, hx t, map_smul]
    exact ({ toFun := fun x ↦ ⟨g x.1, hmap g hconj x.2⟩
             invFun := fun y ↦ ⟨g.symm y.1,
               hmap g.symm (fun t ↦ by rw [← hconj t, show g.symm = g⁻¹ from rfl]; group) y.2⟩
             left_inv := fun _ ↦ Subtype.ext (g.symm_apply_apply _)
             right_inv := fun _ ↦ Subtype.ext (g.apply_symm_apply _)
             map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
             map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) } :
      algCocharWeightSpace μ₁ p ≃ₗ[L] algCocharWeightSpace μ₂ p).finrank_eq
  · classical
    have : FiniteDimensional L (L ⊗[ℚ] Vℚ) :=
      Module.Finite.of_basis ((Module.Basis.ofVectorSpace ℚ Vℚ).baseChange L)
    let ep (p : ℤ) : algCocharWeightSpace μ₁ p ≃ₗ[L] algCocharWeightSpace μ₂ p :=
      have : FiniteDimensional L (algCocharWeightSpace μ₁ p) :=
        FiniteDimensional.finiteDimensional_submodule _
      have : FiniteDimensional L (algCocharWeightSpace μ₂ p) :=
        FiniteDimensional.finiteDimensional_submodule _
      have : Module.Free L (algCocharWeightSpace μ₁ p) :=
        Module.Free.of_basis (Module.Basis.ofVectorSpace L _)
      have : Module.Free L (algCocharWeightSpace μ₂ p) :=
        Module.Free.of_basis (Module.Basis.ofVectorSpace L _)
      LinearEquiv.ofFinrankEq _ _ (hdim p)
    let e₁ := LinearEquiv.ofBijective (DirectSum.coeLinearMap (algCocharWeightSpace μ₁)) h₁
    let e₂ := LinearEquiv.ofBijective (DirectSum.coeLinearMap (algCocharWeightSpace μ₂)) h₂
    let emap := DFinsupp.mapRange.linearEquiv ep; let g := (e₁.symm.trans emap).trans e₂
    refine ⟨g, Subgroup.mem_top g, fun t ↦ ?_⟩
    have hcomm (u : L ⊗[ℚ] Vℚ) : g (μ₁ t u) = μ₂ t (g u) := by
      obtain ⟨d, rfl⟩ := e₁.surjective u
      refine DirectSum.induction_on d (by simp) (fun p x ↦ ?_)
        (fun _ _ h₁' h₂' ↦ by simp [map_add, h₁', h₂'])
      have hx : e₁ (DirectSum.of _ p x) = x.1 := DirectSum.coeLinearMap_of _ p x
      have hem : emap (DirectSum.of (fun q ↦ algCocharWeightSpace μ₁ q) p x) =
          DirectSum.of (fun q ↦ algCocharWeightSpace μ₂ q) p (ep p x) := by
        ext q; exact if hqp : q = p then by subst hqp; simp [emap]
          else by simp [emap, DirectSum.of_apply, Ne.symm hqp]
      have he₂ (y) : e₂ y = DirectSum.coeLinearMap (algCocharWeightSpace μ₂) y := rfl
      have hgx : g x.1 = (ep p x).1 := by
        change e₂ (emap (e₁.symm x.1)) = (ep p x).1
        rw [← hx, LinearEquiv.symm_apply_apply, hem, he₂, DirectSum.coeLinearMap_of]
      rw [hx, x.2 t, map_smul, hgx, (ep p x).2 t]
    ext u; simp only [mul_apply_eq_comp]; rw [hcomm]; exact congrArg (μ₂ t) (g.apply_symm_apply u)

private theorem isInternal_algCocharWeightSpace_galAct {L : Type*} [Field L] [Algebra ℚ L]
    (Vℚ : Type*) [AddCommGroup Vℚ] [Module ℚ Vℚ] (σ : L ≃ₐ[ℚ] L)
    {μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))}
    (hμ : DirectSum.IsInternal (algCocharWeightSpace μ)) :
    DirectSum.IsInternal (algCocharWeightSpace (cocharGalAct Vℚ σ μ)) := by
  let E := DFinsupp.mapRange.addEquiv (galWeightEquiv Vℚ σ μ)
  have hcomp : ⇑(DirectSum.coeLinearMap (algCocharWeightSpace (cocharGalAct Vℚ σ μ))) =
      fun x ↦ galSemilinear Vℚ σ
        (DirectSum.coeLinearMap (algCocharWeightSpace μ) (E.symm x)) := by
    funext x; obtain ⟨d, rfl⟩ := E.surjective x; rw [E.symm_apply_apply]
    refine DirectSum.induction_on d (by simp) (fun p v ↦ ?_) fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]
    rw [show E (DirectSum.of (fun q ↦ algCocharWeightSpace μ q) p v) =
        DirectSum.of (fun q ↦ algCocharWeightSpace (cocharGalAct Vℚ σ μ) q) p
          (galWeightEquiv Vℚ σ μ p v) from by
      ext q; exact if hqp : q = p then by subst hqp; simp [E]
        else by simp [E, DirectSum.of_apply, Ne.symm hqp],
      DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]; rfl
  change Function.Bijective (DirectSum.coeLinearMap (algCocharWeightSpace (cocharGalAct Vℚ σ μ)))
  rw [hcomp]; exact ((galSemilinear Vℚ σ).bijective.comp hμ).comp E.symm.bijective
section CMTorusReflex
variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
attribute [-instance] DivisionRing.toRatAlgebra in
private noncomputable def cmSplitLinearMap (H : Subgroup Gal(L/ℚ)) :
    (L ⊗[ℚ] IntermediateField.fixedField H) →ₗ[L] ((Gal(L/ℚ) ⧸ H) → L) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦
        { toFun := fun x d ↦ c * IntermediateField.cosetAlgHom H d x
          map_add' := fun _ _ ↦ (by ext d; simp [mul_add])
          map_smul' := fun _ _ ↦ (by ext d; simp [Algebra.smul_def, mul_left_comm]) }
      map_add' := fun _ _ ↦ (by ext x d; simp [add_mul])
      map_smul' := fun _ _ ↦ (by ext x d; simp [mul_assoc]) }

attribute [-instance] DivisionRing.toRatAlgebra in
/-- $L$-linear splitting of $L \otimes_{\mathbb{Q}} L^H$ over $\mathrm{Gal}(L/\mathbb{Q})/H$. -/
noncomputable def cmSplitEquiv (H : Subgroup Gal(L/ℚ)) :
    (L ⊗[ℚ] IntermediateField.fixedField H) ≃ₗ[L] ((Gal(L/ℚ) ⧸ H) → L) := by classical
  let _ : Fintype (Gal(L/ℚ) ⧸ H) := Fintype.ofFinite (Gal(L/ℚ) ⧸ H)
  let K := IntermediateField.fixedField H
  have hfin : Module.finrank L (L ⊗[ℚ] K) = Module.finrank L ((Gal(L/ℚ) ⧸ H) → L) := by
    let b := Module.Basis.ofVectorSpace ℚ K
    rw [Module.finrank_eq_card_basis (b.baseChange L), ← Module.finrank_eq_card_basis b,
      Module.finrank_pi, ← Nat.card_eq_fintype_card,
      IntermediateField.card_quotient_eq_finrank_fixedField H]
  have hsurj : Function.Surjective (cmSplitLinearMap H) := by
    by_contra hns; obtain ⟨α, hα0, hαker⟩ := Submodule.exists_le_ker_of_lt_top _
      (lt_top_iff_ne_top.mpr fun htop ↦ hns (LinearMap.range_eq_top.mp htop))
    let c : (Gal(L/ℚ) ⧸ H) → L := fun d ↦ α (Pi.single d 1)
    have hlin : ∑ d : Gal(L/ℚ) ⧸ H,
        c d • (fun x : K ↦ IntermediateField.cosetAlgHom H d x) = 0 := by
      ext x; have h0 := hαker ⟨1 ⊗ₜ[ℚ] x, rfl⟩
      rw [LinearMap.mem_ker, show cmSplitLinearMap H (1 ⊗ₜ[ℚ] x) =
          ∑ d : Gal(L/ℚ) ⧸ H, IntermediateField.cosetAlgHom H d x • Pi.single d (1 : L) from by
        ext e; simp [cmSplitLinearMap, Finset.sum_apply, Pi.single_apply], map_sum] at h0
      simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
    have hli := (linearIndependent_monoidHom K L).comp
      (fun d ↦ (IntermediateField.cosetAlgHom H d).toRingHom.toMonoidHom)
      fun _ _ hd ↦ IntermediateField.cosetAlgHom_injective H
        (AlgHom.ext fun x ↦ DFunLike.congr_fun hd x)
    have hc0 := fun d ↦ linearIndependent_iff'.mp hli Finset.univ c hlin d (Finset.mem_univ d)
    exact hα0 (LinearMap.ext fun f ↦ by
      rw [show f = ∑ d, f d • Pi.single d (1 : L) from by
        ext e; simp [Finset.sum_apply, Pi.single_apply], map_sum]; simp [c, hc0])
  have _ : FiniteDimensional L (L ⊗[ℚ] K) :=
    Module.Finite.of_basis ((Module.Basis.ofVectorSpace ℚ K).baseChange L)
  exact LinearEquiv.ofBijective (cmSplitLinearMap H)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

@[simp] theorem cmSplitEquiv_tmul (H : Subgroup Gal(L/ℚ)) (c : L)
    (x : IntermediateField.fixedField H) (d : Gal(L/ℚ) ⧸ H) :
    cmSplitEquiv H (c ⊗ₜ[ℚ] x) d = c * IntermediateField.cosetAlgHom H d x := by
  rw [cmSplitEquiv]; rfl

theorem cmSplitEquiv_galSemilinear (H : Subgroup Gal(L/ℚ)) (σ : L ≃ₐ[ℚ] L)
    (u : L ⊗[ℚ] IntermediateField.fixedField H) (d : Gal(L/ℚ) ⧸ H) :
    cmSplitEquiv H (galSemilinear (IntermediateField.fixedField H) σ u) d =
      σ (cmSplitEquiv H u (σ⁻¹ • d)) := by
  induction u using TensorProduct.inductionOn with
  | tmul c x => rw [galSemilinear_tmul, cmSplitEquiv_tmul, cmSplitEquiv_tmul, map_mul,
      ← IntermediateField.cosetAlgHom_smul H σ (σ⁻¹ • d) x, smul_inv_smul]
  | add _ _ h₁ h₂ => simp [h₁, h₂, map_add]

/-- CM algebraic torus $T_E(L) \le \mathrm{GL}_L(L \otimes_{\mathbb{Q}} L^H)$. -/
noncomputable def cmTorus (H : Subgroup Gal(L/ℚ)) :
    Subgroup ((L ⊗[ℚ] IntermediateField.fixedField H) ≃ₗ[L]
      (L ⊗[ℚ] IntermediateField.fixedField H)) where
  carrier := {g | ∃ d : (Gal(L/ℚ) ⧸ H) → Lˣ,
    ∀ u (c : Gal(L/ℚ) ⧸ H), cmSplitEquiv H (g u) c = (d c : L) * cmSplitEquiv H u c}
  one_mem' := ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := let ⟨d₁, hd₁⟩ := h₁; let ⟨d₂, hd₂⟩ := h₂
    ⟨fun c ↦ d₁ c * d₂ c, fun u c ↦ by simp [hd₁, hd₂, mul_assoc]⟩
  inv_mem' {g} hg := by
    obtain ⟨d, hd⟩ := hg; refine ⟨fun c ↦ (d c)⁻¹, fun u c ↦ ?_⟩
    have h1 := hd (g.symm u) c; rw [LinearEquiv.apply_symm_apply] at h1
    change cmSplitEquiv H (g.symm u) c = _; rw [h1, ← mul_assoc, Units.inv_mul, one_mul]

theorem cmTorus_comm (H : Subgroup Gal(L/ℚ))
    {g₁ g₂ : (L ⊗[ℚ] IntermediateField.fixedField H) ≃ₗ[L] (L ⊗[ℚ] IntermediateField.fixedField H)}
    (h₁ : g₁ ∈ cmTorus H) (h₂ : g₂ ∈ cmTorus H) : g₁ * g₂ = g₂ * g₁ := by
  rcases h₁ with ⟨d₁, hd₁⟩; rcases h₂ with ⟨d₂, hd₂⟩
  ext u; apply (cmSplitEquiv H).injective; ext c; simp only [mul_apply_eq_comp, hd₁, hd₂]; ring

theorem isGalStableGroup_cmTorus (H : Subgroup Gal(L/ℚ)) :
    IsGalStableGroup (IntermediateField.fixedField H) (cmTorus H) := by
  intro σ g ⟨d, hd⟩; refine ⟨fun c ↦ Units.map σ.toAlgHom.toMonoidHom (d (σ⁻¹ • c)), fun u c ↦ ?_⟩
  rw [galActGL_apply, cmSplitEquiv_galSemilinear, hd, map_mul]; congr 1
  have hpre := cmSplitEquiv_galSemilinear H σ ((galSemilinear _ σ).symm u) c
  rw [LinearEquiv.apply_symm_apply] at hpre; exact hpre.symm

private noncomputable def cmCosetUnit (H : Subgroup Gal(L/ℚ)) (S : Set Gal(L/ℚ))
    (t : Lˣ) (c : Gal(L/ℚ) ⧸ H) : Lˣ := by
  classical exact if c ∈ (QuotientGroup.mk '' S : Set (Gal(L/ℚ) ⧸ H)) then t else 1

/-- CM Hodge cocharacter $\mu_S : L^\times \to \mathrm{GL}_L(L \otimes_{\mathbb{Q}} L^H)$. -/
noncomputable def cmHodgeCochar (H : Subgroup Gal(L/ℚ)) (S : Set Gal(L/ℚ)) :
    Lˣ →* ((L ⊗[ℚ] IntermediateField.fixedField H) ≃ₗ[L] (L ⊗[ℚ] IntermediateField.fixedField H)) :=
  let Ψ := cmSplitEquiv H
  { toFun := fun t ↦ (Ψ.trans
      { toFun := fun f c ↦ (cmCosetUnit H S t c : L) * f c
        invFun := fun f c ↦ ((cmCosetUnit H S t c)⁻¹ : Lˣ) * f c
        left_inv := fun _ ↦ (by ext c; simp only [← mul_assoc, Units.inv_mul, one_mul])
        right_inv := fun _ ↦ (by ext c; simp only [← mul_assoc, Units.mul_inv, one_mul])
        map_add' := fun _ _ ↦ (by ext c; simp [mul_add])
        map_smul' := fun _ _ ↦ (by ext c; simp [mul_left_comm]) }).trans Ψ.symm
    map_one' := (by ext u; apply Ψ.injective; ext c; simp [Ψ, cmCosetUnit])
    map_mul' := fun t₁ t₂ ↦ (by
      ext u; apply Ψ.injective; ext c
      have hm : cmCosetUnit H S (t₁ * t₂) c = cmCosetUnit H S t₁ c * cmCosetUnit H S t₂ c := by
        simp only [cmCosetUnit]; split_ifs <;> simp
      simp [Ψ, mul_apply_eq_comp, hm, mul_assoc]) }

private theorem cmSplitEquiv_cmHodgeCochar (H : Subgroup Gal(L/ℚ)) (S : Set Gal(L/ℚ))
    (t : Lˣ) (u : L ⊗[ℚ] IntermediateField.fixedField H) (c : Gal(L/ℚ) ⧸ H) :
    cmSplitEquiv H (cmHodgeCochar H S t u) c = (cmCosetUnit H S t c : L) * cmSplitEquiv H u c := by
  rw [cmHodgeCochar]; simp

theorem cmHodgeCochar_mem_cmTorus (H : Subgroup Gal(L/ℚ)) (S : Set Gal(L/ℚ)) (t : Lˣ) :
    cmHodgeCochar H S t ∈ cmTorus H :=
  ⟨fun c ↦ cmCosetUnit H S t c, fun u c ↦ cmSplitEquiv_cmHodgeCochar H S t u c⟩

theorem cocharConjugacyStabilizer_cmHodgeCochar [CharZero L] (H : Subgroup Gal(L/ℚ))
    (S : Set Gal(L/ℚ)) (hSH : ∀ s ∈ S, ∀ h ∈ H, s * h ∈ S) :
    cocharConjugacyStabilizer (cmTorus H) (isGalStableGroup_cmTorus H) (cmHodgeCochar H S) =
      Subgroup.reflexStabilizer S := by classical
  ext σ; rw [mem_cocharConjugacyStabilizer_iff, Subgroup.mem_reflexStabilizer_iff]
  let S' : Set (Gal(L/ℚ) ⧸ H) := QuotientGroup.mk '' S
  have hab : CocharConjugate (cmTorus H) (cmHodgeCochar H S)
        (cocharGalAct (IntermediateField.fixedField H) σ (cmHodgeCochar H S)) ↔
      cmHodgeCochar H S = cocharGalAct (IntermediateField.fixedField H) σ (cmHodgeCochar H S) :=
    ⟨fun ⟨g, hg, hc⟩ ↦ by
      ext t u; have h1 := hc t; rw [cmTorus_comm H hg (cmHodgeCochar_mem_cmTorus H S t),
        mul_assoc, mul_inv_cancel, mul_one] at h1; exact congrArg (fun e : _ ≃ₗ[L] _ ↦ e u) h1,
      fun heq ↦ heq ▸ cocharConjugate_refl _ _⟩
  have hact (t : Lˣ) (u : L ⊗[ℚ] IntermediateField.fixedField H) (c : Gal(L/ℚ) ⧸ H) :
      cmSplitEquiv H (cocharGalAct _ σ (cmHodgeCochar H S) t u) c =
        (cmCosetUnit H S t (σ⁻¹ • c) : L) * cmSplitEquiv H u c := by
    rw [cocharGalAct_apply, galActGL_apply, cmSplitEquiv_galSemilinear, cmSplitEquiv_cmHodgeCochar,
      map_mul]
    have hpre := cmSplitEquiv_galSemilinear H σ ((galSemilinear _ σ).symm u) c
    rw [LinearEquiv.apply_symm_apply] at hpre; rw [← hpre]; congr 1
    simp only [cmCosetUnit]; split_ifs <;> simp
  rw [hab]; refine ⟨fun heq g ↦ ?_, fun hstab ↦ ?_⟩
  · have hcos (c : Gal(L/ℚ) ⧸ H) : σ⁻¹ • c ∈ S' ↔ c ∈ S' := by
      let t₂ : Lˣ := Units.mk0 (2 : L) (by norm_num)
      have hval := congrArg (fun μ : Lˣ →* (_ ≃ₗ[L] _) ↦
        cmSplitEquiv H (μ t₂ ((cmSplitEquiv H).symm (Pi.single c (1 : L)))) c) heq
      rw [cmSplitEquiv_cmHodgeCochar, hact] at hval
      simp only [LinearEquiv.apply_symm_apply, Pi.single_eq_same, mul_one, cmCosetUnit] at hval
      by_cases h1 : c ∈ S' <;> by_cases h2 : σ⁻¹ • c ∈ S' <;> simp [S', h1, h2, t₂] at hval ⊢
    have hinv := hcos (QuotientGroup.mk (σ * g))
    change (QuotientGroup.mk (σ⁻¹ * (σ * g)) : Gal(L/ℚ) ⧸ H) ∈ S' ↔ _ at hinv
    rw [inv_mul_cancel_left, Subgroup.mk_mem_image_iff_of_mul_mem hSH,
      Subgroup.mk_mem_image_iff_of_mul_mem hSH] at hinv; exact hinv.symm
  · ext t u; apply (cmSplitEquiv H).injective; ext c; rw [cmSplitEquiv_cmHodgeCochar, hact]
    induction c using QuotientGroup.induction_on with | _ g =>
    have hmem : σ⁻¹ • (QuotientGroup.mk g : Gal(L/ℚ) ⧸ H) ∈ QuotientGroup.mk '' S ↔
        (QuotientGroup.mk g : Gal(L/ℚ) ⧸ H) ∈ QuotientGroup.mk '' S := by
      change (QuotientGroup.mk (σ⁻¹ * g) : Gal(L/ℚ) ⧸ H) ∈ S' ↔ (QuotientGroup.mk g : _) ∈ S'
      rw [Subgroup.mk_mem_image_iff_of_mul_mem hSH, Subgroup.mk_mem_image_iff_of_mul_mem hSH]
      exact ((Subgroup.reflexStabilizer S).inv_mem hstab) g
    simp only [cmCosetUnit, hmem]

theorem cocharReflexField_cmHodgeCochar [CharZero L] (H : Subgroup Gal(L/ℚ))
    (S : Set Gal(L/ℚ)) (hSH : ∀ s ∈ S, ∀ h ∈ H, s * h ∈ S) :
    cocharReflexField (cmTorus H) (isGalStableGroup_cmTorus H) (cmHodgeCochar H S) =
      IntermediateField.reflexField S := by
  rw [cocharReflexField, cocharConjugacyStabilizer_cmHodgeCochar H S hSH,
    IntermediateField.reflexField_def]
end CMTorusReflex
/-- **Reflex-Field Galois Stabilizer Determination Theorem**. -/
theorem hodgeCocharConjugacy_reflexStabilizer_field
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {Vℚ : Type*} [AddCommGroup Vℚ] [Module ℚ Vℚ] [FiniteDimensional ℚ Vℚ] :
    (∀ (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (hG : IsGalStableGroup Vℚ G)
        (μ₁ μ₂ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))),
        CocharConjugate G μ₁ μ₂ →
          cocharConjugacyStabilizer G hG μ₁ = cocharConjugacyStabilizer G hG μ₂) ∧
      (∀ (G₁ G₂ : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ)))
        (hG₁ : IsGalStableGroup Vℚ G₁) (hG₂ : IsGalStableGroup Vℚ G₂)
        (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))), G₁ ≤ G₂ →
          cocharConjugacyStabilizer G₁ hG₁ μ ≤ cocharConjugacyStabilizer G₂ hG₂ μ ∧
            cocharReflexField G₂ hG₂ μ ≤ cocharReflexField G₁ hG₁ μ) ∧
      (∀ (G : Subgroup ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))) (hG : IsGalStableGroup Vℚ G)
        (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))),
        (cocharReflexField G hG μ).fixingSubgroup = cocharConjugacyStabilizer G hG μ) ∧
      (∀ (μ : Lˣ →* ((L ⊗[ℚ] Vℚ) ≃ₗ[L] (L ⊗[ℚ] Vℚ))),
        DirectSum.IsInternal (algCocharWeightSpace μ) →
          cocharConjugacyStabilizer ⊤ (fun _ _ _ ↦ Subgroup.mem_top _) μ = ⊤ ∧
            cocharReflexField ⊤ (fun _ _ _ ↦ Subgroup.mem_top _) μ = ⊥) ∧
      (∀ (H : Subgroup Gal(L/ℚ)) (S : Set Gal(L/ℚ)), (∀ s ∈ S, ∀ h ∈ H, s * h ∈ S) →
        cocharConjugacyStabilizer (cmTorus H) (isGalStableGroup_cmTorus H) (cmHodgeCochar H S) =
            Subgroup.reflexStabilizer S ∧
          cocharReflexField (cmTorus H) (isGalStableGroup_cmTorus H) (cmHodgeCochar H S) =
            IntermediateField.reflexField S) := by
  refine ⟨?_, ?_, fun _ _ _ ↦ IntermediateField.fixingSubgroup_fixedField _, ?_, fun H S hSH ↦
    ⟨cocharConjugacyStabilizer_cmHodgeCochar H S hSH, cocharReflexField_cmHodgeCochar H S hSH⟩⟩
  · intro G hG μ₁ μ₂ h12; ext σ; simp only [mem_cocharConjugacyStabilizer_iff]
    exact ⟨fun h ↦ h12.symm.trans (h.trans (h12.galAct hG σ)),
      fun h ↦ h12.trans (h.trans (h12.symm.galAct hG σ))⟩
  · intro G₁ G₂ hG₁ hG₂ μ hle
    have hstab : cocharConjugacyStabilizer G₁ hG₁ μ ≤ cocharConjugacyStabilizer G₂ hG₂ μ :=
      fun _ ⟨g, hg, hc⟩ ↦ ⟨g, hle hg, hc⟩
    exact ⟨hstab, fun _ hx ⟨σ, hσ⟩ ↦ hx ⟨σ, hstab hσ⟩⟩
  · intro μ hμ
    have htop : cocharConjugacyStabilizer ⊤ (fun _ _ _ ↦ Subgroup.mem_top _) μ = ⊤ := by
      ext σ; refine ⟨fun _ ↦ Subgroup.mem_top σ, fun _ ↦ ?_⟩
      change CocharConjugate ⊤ μ (cocharGalAct Vℚ σ μ)
      rw [cocharConjugate_top_iff_finrank_eq hμ (isInternal_algCocharWeightSpace_galAct Vℚ σ hμ)]
      exact fun p ↦ (finrank_algCocharWeightSpace_galAct Vℚ σ μ p).symm
    refine ⟨htop, ?_⟩
    change IntermediateField.fixedField (cocharConjugacyStabilizer ⊤ _ μ) = ⊥
    rw [htop, ← IntermediateField.fixingSubgroup_bot]; exact IsGalois.fixedField_fixingSubgroup ⊥
end ReflexFieldStabilizer

/-! ### 6. Non-Degenerate Positive and Negative Witnesses -/
section Witnesses
/-- Positive `PolarizedDeligneRep` witness on `StandardWeightOne (Fin 1)`. -/
noncomputable def standardWeightOneDatum :
    DeligneTorusRepDatum (StandardWeightOne.isBaseChange_latticeToRational (Fin 1))
      (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1 :=
  PolarizedDeligneRep.ofIntegral (StandardWeightOne.isBaseChange_latticeToRational (Fin 1))
    (StandardWeightOne.polarization (Fin 1))

theorem standardWeightOneDatum_pos_witness :
    Nontrivial standardWeightOneDatum.infinitesimalIsometries ∧
      (∃ X ∈ standardWeightOneDatum.infinitesimalIsometries, X ≠ 0 ∧
        0 < (LinearMap.trace ℂ _ ((-(standardWeightOneDatum.cartanInvolution X)) ∘ₗ X)).re) ∧
      Hodge.Polarization.IsDeligneLieSubalgebra (StandardWeightOne.polarization (Fin 1))
        (StandardWeightOne.polarization (Fin 1)).infinitesimalIsometries := by
  have hnt : Nontrivial standardWeightOneDatum.infinitesimalIsometries := by
    rw [standardWeightOneDatum, PolarizedDeligneRep.ofIntegral_infinitesimalIsometries]
    exact Hodge.standardWeightOneInfinitesimalIsometries_nontrivial
  obtain ⟨X, hX0⟩ := exists_ne (0 : standardWeightOneDatum.infinitesimalIsometries)
  exact ⟨hnt, ⟨X.1, X.2, by simpa using hX0,
    (standardWeightOneDatum.cartanTrace_self_pos X.2 (by simpa using hX0)).1⟩,
    Hodge.isDeligneLieSubalgebra_standardWeightOne⟩

/-- Weight-$1$, Hodge-level-$3$ `DeligneTorusRepDatum` witness on $(\mathbb{Z}^2, J_1)$. -/
noncomputable def levelThreeWeightOneDatum :
    DeligneTorusRepDatum (StandardWeightOne.isBaseChange_latticeToRational (Fin 1))
      (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1 :=
  PolarizedDeligneRep.ofIntegral (StandardWeightOne.isBaseChange_latticeToRational (Fin 1))
    Hodge.levelThreeWeightOnePolarization

theorem levelThreeWeightOneDatum_separation_witness :
    (∃ X ∈ levelThreeWeightOneDatum.infinitesimalIsometries, X ≠ 0 ∧
        0 < (LinearMap.trace ℂ _ ((-(levelThreeWeightOneDatum.cartanInvolution X)) ∘ₗ X)).re) ∧
      ¬ Hodge.Polarization.IsDeligneLieSubalgebra Hodge.levelThreeWeightOnePolarization
          Hodge.levelThreeWeightOnePolarization.infinitesimalIsometries := by
  have hnt : Nontrivial levelThreeWeightOneDatum.infinitesimalIsometries := by
    rw [levelThreeWeightOneDatum, PolarizedDeligneRep.ofIntegral_infinitesimalIsometries]
    exact Hodge.levelThreeWeightOneInfinitesimalIsometries_nontrivial
  obtain ⟨X, hX0⟩ := exists_ne (0 : levelThreeWeightOneDatum.infinitesimalIsometries)
  exact ⟨⟨X.1, X.2, by simpa using hX0,
    (levelThreeWeightOneDatum.cartanTrace_self_pos X.2 (by simpa using hX0)).1⟩,
    Hodge.not_isDeligneLieSubalgebra_levelThreeWeightOne⟩

/-- Non-degenerate CM reflex-field witness on `CyclotomicField 4 ℚ` ($\mathbb{Q}(i)$). -/
theorem cyclotomicFour_reflex_witness :
    Subgroup.reflexStabilizer ({Multiplicative.ofAdd (0 : ZMod 4),
      Multiplicative.ofAdd (1 : ZMod 4)} : Set (Multiplicative (ZMod 4))) = ⊥ ∧
      (∃ Φ : Finset (CyclotomicField 4 ℚ →+* ℂ),
        have := NumberField.IsCMField.isCMField_cyclotomicField_four
        NumberField.IsCMField.IsCMType (CyclotomicField 4 ℚ) Φ) ∧
      (have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
          CyclotomicField.isCyclotomicExtension 4 ℚ
        have : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
        cocharConjugacyStabilizer (cmTorus (L := CyclotomicField 4 ℚ) ⊥)
            (isGalStableGroup_cmTorus ⊥) (cmHodgeCochar (L := CyclotomicField 4 ℚ) ⊥ {1}) = ⊥ ∧
          cocharReflexField (cmTorus (L := CyclotomicField 4 ℚ) ⊥)
            (isGalStableGroup_cmTorus ⊥) (cmHodgeCochar (L := CyclotomicField 4 ℚ) ⊥ {1}) = ⊤) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  have h1 : ∀ s ∈ ({1} : Set Gal(CyclotomicField 4 ℚ / ℚ)),
      ∀ h ∈ (⊥ : Subgroup Gal(CyclotomicField 4 ℚ / ℚ)), s * h ∈ ({1} : Set _) :=
    fun s hs h hh ↦ by rw [Subgroup.mem_bot] at hh; simpa [hh] using hs
  have hstab : Subgroup.reflexStabilizer ({1} : Set Gal(CyclotomicField 4 ℚ / ℚ)) = ⊥ :=
    eq_bot_iff.mpr fun σ hσ ↦ by simpa [Subgroup.mem_reflexStabilizer_iff] using
      ((Subgroup.mem_reflexStabilizer_iff.mp hσ) 1).mpr rfl
  refine ⟨Subgroup.reflexStabilizer_cyclicQuartic_eq_bot,
    NumberField.IsCMField.exists_isCMType_and_not_isCMType_cyclotomicField_four.1,
    (cocharConjugacyStabilizer_cmHodgeCochar ⊥ {1} h1).trans hstab, ?_⟩
  rw [cocharReflexField_cmHodgeCochar ⊥ {1} h1, IntermediateField.reflexField_def, hstab,
    IntermediateField.fixedField_bot]
end Witnesses

end NumberTheory.DeligneTorusConeLattice
