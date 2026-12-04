module

public import PaperLib.RepresentationTheory.Reductive.UnitaryEndoscopy.UnitaryGaloisCohomology
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.Padic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Units

/-!
# Tate–Nakayama Duality, Dual Torus Component Groups, and Kottwitz Reciprocity

This module constructs the dual-torus Galois fixed-point component group `π₀(T̂^Γ)` for
products of norm-1 and hyperbolic unitary tori, establishes the local Tate–Nakayama
pairing and character bijection between `π₀(T̂^Γ)` and characters of `H¹(Γ, T)`, proves
the endoscopic bipartition and quotient duality isomorphism
`π₀(T̂^Γ) / π₀(Ĝ^Γ) ≃* Hom(ker(H¹(F, T) → H¹(F, U)), ℂˣ)`, and deduces the global
Kottwitz–Tate–Nakayama product formula and adelic Hasse obstruction over any number
field `K` and over `ℚ` directly from Hilbert's reciprocity law, together with concrete
reciprocity and obstruction witnesses over `ℚ`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace PaperLib.UnitaryEndoscopy

open TauCeti

/-! ### Part 1: Dual Torus Galois Invariants and Component Group `π₀(T̂^Γ)` -/

section DualTorusComponents

/-- Fixed subgroup `{z ∈ ℂˣ | z⁻¹ = z}` of the inversion Galois action on the dual
torus `ℂˣ` of a norm-1 unitary factor. -/
def dualNormOneFixed : Subgroup ℂˣ where
  carrier := {z : ℂˣ | z⁻¹ = z}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [mul_inv, ha, hb, mul_comm]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [inv_inv, ha]

theorem dualNormOneFixed_def :
    (dualNormOneFixed : Set ℂˣ) = {z : ℂˣ | z⁻¹ = z} := by rfl

@[simp]
theorem mem_dualNormOneFixed_iff {z : ℂˣ} :
    z ∈ dualNormOneFixed ↔ z⁻¹ = z := by rfl

theorem mem_dualNormOneFixed_iff_sq_eq_one {z : ℂˣ} :
    z ∈ dualNormOneFixed ↔ z ^ 2 = 1 := by
  rw [mem_dualNormOneFixed_iff, sq, inv_eq_iff_mul_eq_one]

theorem mem_dualNormOneFixed_iff_eq_one_or_neg_one {z : ℂˣ} :
    z ∈ dualNormOneFixed ↔ z = 1 ∨ z = -1 := by
  rw [mem_dualNormOneFixed_iff_sq_eq_one]
  constructor
  · intro hz
    have hval : (z : ℂ) ^ 2 = 1 := by
      simpa [sq] using congrArg Units.val hz
    rcases sq_eq_one_iff.mp hval with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl) <;> simp

private theorem units_intCast_complex_eq_one_or_neg_one (ε : ℤˣ) :
    Units.map (Int.castRingHom ℂ).toMonoidHom ε = 1 ∨
      Units.map (Int.castRingHom ℂ).toMonoidHom ε = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left; exact Units.ext (by simp)
  · right; exact Units.ext (by simp)

private theorem units_intCast_complex_mem_dualNormOneFixed (ε : ℤˣ) :
    Units.map (Int.castRingHom ℂ).toMonoidHom ε ∈ dualNormOneFixed :=
  mem_dualNormOneFixed_iff_eq_one_or_neg_one.mpr
    (units_intCast_complex_eq_one_or_neg_one ε)

private theorem units_intCast_complex_neg_one :
    Units.map (Int.castRingHom ℂ).toMonoidHom (-1) = -1 :=
  Units.ext (by simp)

private theorem units_intCast_complex_injective :
    Function.Injective (Units.map (Int.castRingHom ℂ).toMonoidHom) := by
  intro a b hab
  have hval := congrArg Units.val hab
  change ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) at hval
  exact Units.ext (Int.cast_injective hval)

/-- Multiplicative isomorphism between the fixed points of inversion on `ℂˣ` and `ℤˣ`. -/
noncomputable def dualNormOneFixedEquivSign : dualNormOneFixed ≃* ℤˣ := by
  classical
  exact
    { toFun := fun z ↦ if z.1 = -1 then -1 else 1
      invFun := fun ε ↦ ⟨Units.map (Int.castRingHom ℂ).toMonoidHom ε,
        units_intCast_complex_mem_dualNormOneFixed ε⟩
      left_inv := fun z ↦ by
        rcases mem_dualNormOneFixed_iff_eq_one_or_neg_one.mp z.2 with hz | hz
        · apply Subtype.ext
          simp [hz]
        · apply Subtype.ext
          simp [hz]
      right_inv := fun ε ↦ by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · have hne : (1 : ℂˣ) ≠ -1 := by
            intro h
            have hval := congrArg Units.val h
            norm_num at hval
          simp [hne]
        · simp
      map_mul' := fun a b ↦ by
        rcases mem_dualNormOneFixed_iff_eq_one_or_neg_one.mp a.2 with ha | ha <;>
          rcases mem_dualNormOneFixed_iff_eq_one_or_neg_one.mp b.2 with hb | hb <;>
          have hne : (1 : ℂˣ) ≠ -1 := by
            intro h
            have hval := congrArg Units.val h
            norm_num at hval
        · change (if a.1 * b.1 = -1 then (-1 : ℤˣ) else 1) = _
          simp [ha, hb, hne]
        · change (if a.1 * b.1 = -1 then (-1 : ℤˣ) else 1) = _
          simp [ha, hb, hne]
        · change (if a.1 * b.1 = -1 then (-1 : ℤˣ) else 1) = _
          simp [ha, hb, hne]
        · change (if a.1 * b.1 = -1 then (-1 : ℤˣ) else 1) = _
          simp [ha, hb, hne] }

theorem dualNormOneFixedEquivSign_one : dualNormOneFixedEquivSign 1 = 1 :=
  map_one dualNormOneFixedEquivSign

@[simp]
theorem dualNormOneFixedEquivSign_neg_one :
    dualNormOneFixedEquivSign ⟨-1, mem_dualNormOneFixed_iff_eq_one_or_neg_one.mpr (Or.inr rfl)⟩ =
      -1 := by
  have h := dualNormOneFixedEquivSign.apply_symm_apply (-1)
  refine Eq.trans ?_ h
  congr 1
  exact Subtype.ext units_intCast_complex_neg_one.symm

@[simp]
theorem dualNormOneFixedEquivSign_symm_apply (ε : ℤˣ) :
    (dualNormOneFixedEquivSign.symm ε : ℂˣ) = Units.map (Int.castRingHom ℂ).toMonoidHom ε := by
  rfl

/-- `dualNormOneFixed` is a finite discrete subgroup of `ℂˣ`. -/
theorem isDiscrete_dualNormOneFixed : DiscreteTopology dualNormOneFixed := by
  have hfin : Finite dualNormOneFixed :=
    Finite.of_equiv ℤˣ dualNormOneFixedEquivSign.symm.toEquiv
  exact Finite.instDiscreteTopology

/-- Connected components of `dualNormOneFixed` are canonically isomorphic to `ℤˣ`. -/
noncomputable def connectedComponentsDualNormOneFixedEquiv :
    ConnectedComponents dualNormOneFixed ≃ ℤˣ := by
  have := isDiscrete_dualNormOneFixed
  refine
    { toFun := Quotient.lift dualNormOneFixedEquivSign fun a b hab ↦ ?_
      invFun := fun ε ↦ ConnectedComponents.mk (dualNormOneFixedEquivSign.symm ε)
      left_inv := fun c ↦ Quotient.inductionOn' c fun z ↦ by
        change ConnectedComponents.mk (dualNormOneFixedEquivSign.symm
          (dualNormOneFixedEquivSign z)) = ConnectedComponents.mk z
        rw [dualNormOneFixedEquivSign.symm_apply_apply]
      right_inv := fun ε ↦ dualNormOneFixedEquivSign.apply_symm_apply ε }
  have hsub : connectedComponent a = connectedComponent b := hab
  have ha : a ∈ connectedComponent b := hsub ▸ mem_connectedComponent
  rw [connectedComponent_eq_singleton] at ha
  rw [Set.mem_singleton_iff.mp ha]

@[simp]
theorem connectedComponentsDualNormOneFixedEquiv_mk (z : dualNormOneFixed) :
    connectedComponentsDualNormOneFixedEquiv (ConnectedComponents.mk z) =
      dualNormOneFixedEquivSign z := by
  rfl

/-- Fixed subgroup `{(z₁, z₂) ∈ ℂˣ × ℂˣ | z₂ = z₁}` of the swap Galois action on the
dual torus of a hyperbolic / induced unitary factor `Res_{L/F} 𝔾_m`. -/
def dualSwapFixed : Subgroup (ℂˣ × ℂˣ) where
  carrier := {p : ℂˣ × ℂˣ | p.2 = p.1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.snd_mul, Prod.fst_mul] at ha hb ⊢
    rw [ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.snd_inv, Prod.fst_inv] at ha ⊢
    rw [ha]

theorem dualSwapFixed_def :
    (dualSwapFixed : Set (ℂˣ × ℂˣ)) = {p : ℂˣ × ℂˣ | p.2 = p.1} := by rfl

@[simp]
theorem mem_dualSwapFixed_iff {p : ℂˣ × ℂˣ} :
    p ∈ dualSwapFixed ↔ p.2 = p.1 := by rfl

/-- Topological group isomorphism `dualSwapFixed ≃ₜ* ℂˣ` projecting onto the first coordinate. -/
def dualSwapFixedEquiv : dualSwapFixed ≃ₜ* ℂˣ where
  toFun p := p.1.1
  invFun z := ⟨(z, z), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk _

@[simp]
theorem dualSwapFixedEquiv_apply (p : dualSwapFixed) :
    dualSwapFixedEquiv p = p.1.1 := by rfl

@[simp]
theorem dualSwapFixedEquiv_symm_apply (z : ℂˣ) :
    (dualSwapFixedEquiv.symm z : ℂˣ × ℂˣ) = (z, z) := by rfl

/-- `ℂˣ` is path-connected via the surjective continuous exponential map `ℂ → ℂˣ`. -/
theorem isPathConnected_complexUnits : PathConnectedSpace ℂˣ := by
  let f : ℂ → ℂˣ := fun z ↦
    ⟨Complex.exp z, Complex.exp (-z), by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
      by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]⟩
  have hf_cont : Continuous f := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    refine Continuous.prodMk Complex.continuous_exp ?_
    exact MulOpposite.continuous_op.comp (Complex.continuous_exp.comp continuous_neg)
  have hf_surj : Function.Surjective f := fun u ↦
    ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩
  exact hf_surj.pathConnectedSpace hf_cont

/-- `ℂˣ` is connected. -/
theorem isConnected_complexUnits : ConnectedSpace ℂˣ := by
  have := isPathConnected_complexUnits
  infer_instance

/-- The fixed subgroup `dualSwapFixed ≃ₜ* ℂˣ` of a hyperbolic dual torus is connected. -/
theorem isConnected_dualSwapFixed : ConnectedSpace dualSwapFixed := by
  have := isPathConnected_complexUnits
  have : PathConnectedSpace dualSwapFixed :=
    dualSwapFixedEquiv.symm.toHomeomorph.pathConnectedSpace
  infer_instance

/-- A hyperbolic dual torus fixed subgroup has a single connected component. -/
theorem subsingleton_connectedComponents_dualSwapFixed :
    Subsingleton (ConnectedComponents dualSwapFixed) := by
  have := isConnected_dualSwapFixed
  infer_instance

/-- Fixed-point subgroup `T̂^Γ` of a product unitary dual torus with norm-1 factors
indexed by `I` and hyperbolic factors indexed by `J`. -/
abbrev DualUnitaryTorusFixed (I J : Type*) : Type _ :=
  (I → dualNormOneFixed) × (J → dualSwapFixed)

private noncomputable def connectedComponentsProdDiscreteConnectedEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [ConnectedSpace Y] :
    ConnectedComponents (X × Y) ≃ X := by
  let y₀ : Y := Classical.arbitrary Y
  refine
    { toFun := Quotient.lift (fun p : X × Y ↦ p.1) fun p q hpq ↦ ?_
      invFun := fun x ↦ ConnectedComponents.mk (x, y₀)
      left_inv := fun c ↦ Quotient.inductionOn' c fun ⟨x, y⟩ ↦ ?_
      right_inv := fun _ ↦ rfl }
  · have hmem : p ∈ connectedComponent q := hpq ▸ mem_connectedComponent
    have hconn : IsConnected (Prod.fst '' connectedComponent q) :=
      isConnected_connectedComponent.image Prod.fst continuous_fst.continuousOn
    have hsub : Prod.fst '' connectedComponent q ⊆ connectedComponent q.1 :=
      hconn.isPreconnected.subset_connectedComponent ⟨q, mem_connectedComponent, rfl⟩
    have hp1 : p.1 ∈ connectedComponent q.1 := hsub ⟨p, hmem, rfl⟩
    rw [connectedComponent_eq_singleton] at hp1
    exact Set.mem_singleton_iff.mp hp1
  · change ConnectedComponents.mk (x, y₀) = ConnectedComponents.mk (x, y)
    apply Quotient.sound
    change connectedComponent (x, y₀) = connectedComponent (x, y)
    have hconn : IsConnected (({x} : Set X) ×ˢ (Set.univ : Set Y)) :=
      isConnected_singleton.prod isConnected_univ
    have hsub : (({x} : Set X) ×ˢ (Set.univ : Set Y)) ⊆ connectedComponent (x, y) :=
      hconn.isPreconnected.subset_connectedComponent ⟨Set.mem_singleton x, trivial⟩
    have hmem0 : (x, y₀) ∈ (({x} : Set X) ×ˢ (Set.univ : Set Y)) :=
      ⟨Set.mem_singleton x, trivial⟩
    exact (connectedComponent_eq (hsub hmem0)).symm

/-- **Dual Torus Component Group Theorem**: for any finite `I` and arbitrary `J`,
`π₀(T̂^Γ) = ConnectedComponents (DualUnitaryTorusFixed I J) ≃ (I → ℤˣ)`. -/
noncomputable def pi0DualUnitaryTorusEquiv {I J : Type*} [Finite I] :
    ConnectedComponents (DualUnitaryTorusFixed I J) ≃ (I → ℤˣ) := by
  have := isDiscrete_dualNormOneFixed
  have := isConnected_dualSwapFixed
  exact connectedComponentsProdDiscreteConnectedEquiv.trans
    (Equiv.piCongrRight fun _ ↦ dualNormOneFixedEquivSign.toEquiv)

@[simp]
theorem pi0DualUnitaryTorusEquiv_mk {I J : Type*} [Finite I]
    (p : DualUnitaryTorusFixed I J) (i : I) :
    pi0DualUnitaryTorusEquiv (ConnectedComponents.mk p) i =
      dualNormOneFixedEquivSign (p.1 i) := by
  dsimp [pi0DualUnitaryTorusEquiv, connectedComponentsProdDiscreteConnectedEquiv]
  rfl

end DualTorusComponents

/-! ### Part 2: Tate–Nakayama Pairing, Character Bijection, and Endoscopic Bipartitions -/

section TateNakayamaDuality

/-- Elementary sign pairing `ℤˣ × ℤˣ → ℂˣ` taking `(-1, -1) ↦ -1` and all other pairs to `1`. -/
def signPairing (κ ε : ℤˣ) : ℂˣ :=
  if κ = -1 ∧ ε = -1 then -1 else 1

theorem signPairing_def (κ ε : ℤˣ) :
    signPairing κ ε = if κ = -1 ∧ ε = -1 then -1 else 1 := by rfl

@[simp]
theorem signPairing_one_left (ε : ℤˣ) : signPairing 1 ε = 1 := by
  rw [signPairing_def]
  have h : (1 : ℤˣ) ≠ -1 := by decide
  simp [h]

@[simp]
theorem signPairing_one_right (κ : ℤˣ) : signPairing κ 1 = 1 := by
  rw [signPairing_def]
  have h : (1 : ℤˣ) ≠ -1 := by decide
  simp [h]

theorem signPairing_neg_one_neg_one : signPairing (-1) (-1) = -1 := by
  rw [signPairing_def]
  simp

theorem signPairing_eq_intCast (ε : ℤˣ) :
    signPairing (-1) ε = Units.map (Int.castRingHom ℂ).toMonoidHom ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [signPairing_neg_one_neg_one, units_intCast_complex_neg_one]

@[simp]
theorem signPairing_neg_one_left (ε : ℤˣ) :
    signPairing (-1) ε = Units.map (Int.castRingHom ℂ).toMonoidHom ε :=
  signPairing_eq_intCast ε

theorem signPairing_comm (κ ε : ℤˣ) : signPairing κ ε = signPairing ε κ := by
  rcases Int.units_eq_one_or κ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp

@[simp]
theorem signPairing_neg_one_right (κ : ℤˣ) :
    signPairing κ (-1) = Units.map (Int.castRingHom ℂ).toMonoidHom κ := by
  rw [signPairing_comm, signPairing_eq_intCast]

theorem signPairing_mul_left (κ₁ κ₂ ε : ℤˣ) :
    signPairing (κ₁ * κ₂) ε = signPairing κ₁ ε * signPairing κ₂ ε := by
  rcases Int.units_eq_one_or κ₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or κ₂ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp

theorem signPairing_mul_right (κ ε₁ ε₂ : ℤˣ) :
    signPairing κ (ε₁ * ε₂) = signPairing κ ε₁ * signPairing κ ε₂ := by
  rw [signPairing_comm, signPairing_mul_left, signPairing_comm κ ε₁, signPairing_comm κ ε₂]

@[simp]
theorem signPairing_sq (κ ε : ℤˣ) : signPairing κ ε ^ 2 = 1 := by
  rcases Int.units_eq_one_or κ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp

@[simp]
theorem signPairing_inv (κ ε : ℤˣ) : (signPairing κ ε)⁻¹ = signPairing κ ε := by
  rw [inv_eq_iff_mul_eq_one, ← sq, signPairing_sq]

@[simp]
theorem norm_signPairing (κ ε : ℤˣ) : ‖(signPairing κ ε : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or κ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp

/-- The local Tate–Nakayama pairing `⟨κ, ε⟩ = ∏_{i ∈ I} signPairing (κ i) (ε i)`
between `π₀(T̂^Γ) ≃ (I → ℤˣ)` and `H¹(Γ, T) ≃ (I → ℤˣ)`. -/
def tateNakayamaPairing {I : Type*} [Fintype I] (κ ε : I → ℤˣ) : ℂˣ :=
  ∏ i : I, signPairing (κ i) (ε i)

theorem tateNakayamaPairing_def {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    tateNakayamaPairing κ ε = ∏ i : I, signPairing (κ i) (ε i) := by rfl

theorem tateNakayamaPairing_comm {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    tateNakayamaPairing κ ε = tateNakayamaPairing ε κ := by
  simp only [tateNakayamaPairing_def]
  exact Finset.prod_congr rfl fun i _ ↦ signPairing_comm (κ i) (ε i)

@[simp]
theorem tateNakayamaPairing_one_left {I : Type*} [Fintype I] (ε : I → ℤˣ) :
    tateNakayamaPairing 1 ε = 1 := by
  simp [tateNakayamaPairing_def]

@[simp]
theorem tateNakayamaPairing_one_right {I : Type*} [Fintype I] (κ : I → ℤˣ) :
    tateNakayamaPairing κ 1 = 1 := by
  simp [tateNakayamaPairing_def]

theorem tateNakayamaPairing_mul_left {I : Type*} [Fintype I] (κ₁ κ₂ ε : I → ℤˣ) :
    tateNakayamaPairing (κ₁ * κ₂) ε =
      tateNakayamaPairing κ₁ ε * tateNakayamaPairing κ₂ ε := by
  simp only [tateNakayamaPairing_def, Pi.mul_apply, signPairing_mul_left, Finset.prod_mul_distrib]

theorem tateNakayamaPairing_mul_right {I : Type*} [Fintype I] (κ ε₁ ε₂ : I → ℤˣ) :
    tateNakayamaPairing κ (ε₁ * ε₂) =
      tateNakayamaPairing κ ε₁ * tateNakayamaPairing κ ε₂ := by
  simp only [tateNakayamaPairing_def, Pi.mul_apply, signPairing_mul_right, Finset.prod_mul_distrib]

@[simp]
theorem tateNakayamaPairing_sq {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    tateNakayamaPairing κ ε ^ 2 = 1 := by
  rw [sq, ← tateNakayamaPairing_mul_right]
  have hε : ε * ε = 1 := funext fun i ↦ by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  rw [hε, tateNakayamaPairing_one_right]

@[simp]
theorem tateNakayamaPairing_inv {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    (tateNakayamaPairing κ ε)⁻¹ = tateNakayamaPairing κ ε := by
  rw [inv_eq_iff_mul_eq_one, ← sq, tateNakayamaPairing_sq]

@[simp]
theorem norm_tateNakayamaPairing {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    ‖(tateNakayamaPairing κ ε : ℂ)‖ = 1 := by
  rw [tateNakayamaPairing_def]
  change ‖Units.coeHom ℂ (∏ i : I, signPairing (κ i) (ε i))‖ = 1
  rw [map_prod, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_signPairing (κ i) (ε i)

@[simp]
theorem tateNakayamaPairing_single {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → ℤˣ) (i : I) (ε : ℤˣ) :
    tateNakayamaPairing κ (Pi.mulSingle i ε) = signPairing (κ i) ε := by
  rw [tateNakayamaPairing_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Character `(I → ℤˣ) →* ℂˣ` associated to `κ : I → ℤˣ` via the Tate–Nakayama pairing. -/
def tateNakayamaChar {I : Type*} [Fintype I] (κ : I → ℤˣ) : (I → ℤˣ) →* ℂˣ where
  toFun ε := tateNakayamaPairing κ ε
  map_one' := tateNakayamaPairing_one_right κ
  map_mul' ε₁ ε₂ := tateNakayamaPairing_mul_right κ ε₁ ε₂

@[simp]
theorem tateNakayamaChar_apply {I : Type*} [Fintype I] (κ ε : I → ℤˣ) :
    tateNakayamaChar κ ε = tateNakayamaPairing κ ε := by rfl

private theorem complexUnits_eq_one_or_neg_one_of_sq_eq_one {z : ℂˣ} (hz : z ^ 2 = 1) :
    z = 1 ∨ z = -1 :=
  mem_dualNormOneFixed_iff_eq_one_or_neg_one.mp (mem_dualNormOneFixed_iff_sq_eq_one.mpr hz)

private theorem pi_eq_prod_mulSingle {I : Type*} [Fintype I] [DecidableEq I] (ε : I → ℤˣ) :
    ε = ∏ i : I, Pi.mulSingle i (ε i) := by
  ext j
  rw [Finset.prod_apply, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.mulSingle_eq_of_ne hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Tate–Nakayama Character Bijection**: `(I → ℤˣ) ≃* ((I → ℤˣ) →* ℂˣ)`. -/
noncomputable def tateNakayamaCharEquiv {I : Type*} [Fintype I] :
    (I → ℤˣ) ≃* ((I → ℤˣ) →* ℂˣ) := by
  classical
  exact
    { toFun := tateNakayamaChar
      invFun := fun χ i ↦ if χ (Pi.mulSingle i (-1)) = -1 then -1 else 1
      left_inv := fun κ ↦ funext fun i ↦ by
        change (if tateNakayamaPairing κ (Pi.mulSingle i (-1)) = -1 then (-1 : ℤˣ) else 1) = κ i
        rw [tateNakayamaPairing_single]
        rcases Int.units_eq_one_or (κ i) with h | h
        · have hne : (1 : ℂˣ) ≠ -1 := by
            intro hc
            have hval := congrArg Units.val hc
            norm_num at hval
          simp [h, hne]
        · simp [h]
      right_inv := fun χ ↦ by
        apply MonoidHom.ext
        intro ε
        change tateNakayamaPairing (fun i ↦ if χ (Pi.mulSingle i (-1)) = -1 then -1 else 1) ε =
          χ ε
        conv_rhs => rw [pi_eq_prod_mulSingle ε]
        rw [map_prod, tateNakayamaPairing_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rcases Int.units_eq_one_or (ε i) with h | h
        · simp [h]
        · rw [h, signPairing_neg_one_right]
          have hsq : (χ (Pi.mulSingle i (-1))) ^ 2 = 1 := by
            rw [← map_pow]
            have hp : (Pi.mulSingle (M := fun _ : I ↦ ℤˣ) i (-1 : ℤˣ)) ^ 2 = 1 := by
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [Pi.mulSingle_eq_of_ne hj]
            rw [hp, map_one]
          rcases complexUnits_eq_one_or_neg_one_of_sq_eq_one hsq with h1 | hneg
          · have hne : (1 : ℂˣ) ≠ -1 := by
              intro hc
              have hval := congrArg Units.val hc
              norm_num at hval
            simp [h1, hne]
          · simp [hneg]
      map_mul' := fun κ₁ κ₂ ↦ by
        apply MonoidHom.ext
        intro ε
        exact tateNakayamaPairing_mul_left κ₁ κ₂ ε }

@[simp]
theorem tateNakayamaCharEquiv_apply {I : Type*} [Fintype I] (κ : I → ℤˣ) :
    tateNakayamaCharEquiv κ = tateNakayamaChar κ := by rfl

section LocalH1Duality

local notation "Γ₂" => Multiplicative (ZMod 2)

/-- Canonical `CommGroup` structure on `H¹(Γ₂, ∀ i, WithNormOneAction (τ i) (hτ i))`
via `commGroupNonabelianH1`, preserving the canonical basepoint `1` definitionally. -/
noncomputable instance instCommGroupH1NormOnePi
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {I : Type*} {Ai : I → Type*} [∀ i, CommRing (Ai i)]
    (τ : ∀ i, Ai i ≃+* Ai i) (hτ : ∀ i, Function.Involutive (τ i)) :
    CommGroup (NonabelianH1 Γ₂ (∀ i, WithNormOneAction (τ i) (hτ i))) :=
  commGroupNonabelianH1

/-- Multiplicative equivalence decomposing `H¹` of a product of norm-1 tori into the product
of component `H¹` groups. -/
noncomputable def nonabelianH1NormOnePiMulEquiv
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {I : Type*} {Ai : I → Type*} [∀ i, CommRing (Ai i)]
    (τ : ∀ i, Ai i ≃+* Ai i) (hτ : ∀ i, Function.Involutive (τ i)) :
    NonabelianH1 Γ₂ (∀ i, WithNormOneAction (τ i) (hτ i)) ≃*
      ∀ i, NonabelianH1 Γ₂ (WithNormOneAction (τ i) (hτ i)) where
  toEquiv := nonabelianH1PiEquiv
  map_mul' x y := nonabelianH1PiEquiv_map_mul x y

/-- Multiplicative isomorphism between `H¹(Γ₂, ∏ᵢ T_i)` for `r` local non-split quadratic
norm-1 factors and `Fin r → ℤˣ`. -/
noncomputable def h1LocalNormOnePiMulEquivSign
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2) :
    NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
        (quadraticConj_involutive (a i : F))) ≃* (Fin r → ℤˣ) :=
  (nonabelianH1NormOnePiMulEquiv
    (fun i : Fin r ↦ quadraticConj (a i : F))
    (fun i : Fin r ↦ quadraticConj_involutive (a i : F))).trans
    (MulEquiv.piCongrRight fun i ↦ h1LocalNormOneEquivSign h2 (a i) (hindex i))

@[simp]
theorem h1LocalNormOnePiMulEquivSign_mk
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2)
    (f : NonabelianH1.Cocycle Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
      (quadraticConj_involutive (a i : F)))) (i : Fin r) :
    h1LocalNormOnePiMulEquivSign h2 a hindex (NonabelianH1.mk f) i =
      h1LocalNormOneEquivSign h2 (a i) (hindex i)
        (NonabelianH1.mk ⟨fun g ↦ f g i, continuous_of_discreteTopology,
          fun g h ↦ congrFun (f.apply_mul g h) i⟩) := by
  change h1LocalNormOneEquivSign h2 (a i) (hindex i)
    (nonabelianH1PiEquiv (NonabelianH1.mk f) i) = _
  rw [nonabelianH1PiEquiv_mk]

private def monoidHomCongrLeft {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]
    (e : G ≃* H) : (H →* A) ≃* (G →* A) where
  toFun χ := χ.comp e.toMonoidHom
  invFun ψ := ψ.comp e.symm.toMonoidHom
  left_inv χ := by ext h; simp
  right_inv ψ := by ext g; simp
  map_mul' χ₁ χ₂ := by ext g; simp

/-- **Local Tate–Nakayama Duality for `H¹(Γ₂, T)`**: canonical multiplicative isomorphism
between `Fin r → ℤˣ` and the character group `Hom(H¹(Γ₂, T), ℂˣ)`. -/
noncomputable def tateNakayamaLocalH1Equiv
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2) :
    (Fin r → ℤˣ) ≃*
      (NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
        (quadraticConj_involutive (a i : F))) →* ℂˣ) :=
  tateNakayamaCharEquiv.trans
    (monoidHomCongrLeft (h1LocalNormOnePiMulEquivSign h2 a hindex))

@[simp]
theorem tateNakayamaLocalH1Equiv_apply
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2)
    (κ : Fin r → ℤˣ)
    (α : NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
      (quadraticConj_involutive (a i : F)))) :
    tateNakayamaLocalH1Equiv h2 a hindex κ α =
      tateNakayamaPairing κ (h1LocalNormOnePiMulEquivSign h2 a hindex α) := by
  rfl

/-- Canonical Tate–Nakayama bijection between the dual-torus component group
`π₀(T̂^Γ)` and characters `H¹(Γ₂, T) →* ℂˣ`. -/
noncomputable def tateNakayamaH1CharEquiv
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (J : Type*) (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2) :
    ConnectedComponents (DualUnitaryTorusFixed (Fin r) J) ≃
      (NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
        (quadraticConj_involutive (a i : F))) →* ℂˣ) :=
  (pi0DualUnitaryTorusEquiv (I := Fin r) (J := J)).trans
    (tateNakayamaLocalH1Equiv h2 a hindex).toEquiv

@[simp]
theorem tateNakayamaH1CharEquiv_mk
    {tΓ : TopologicalSpace Γ₂} [@DiscreteTopology Γ₂ tΓ]
    {F : Type*} [Field F] {r : ℕ} (J : Type*) (h2 : (2 : F) ≠ 0) (a : Fin r → Fˣ)
    (hindex : ∀ i, (quadraticNormSubgroup (a i : F)).index = 2)
    (p : DualUnitaryTorusFixed (Fin r) J)
    (α : NonabelianH1 Γ₂ (∀ i : Fin r, WithNormOneAction (quadraticConj (a i : F))
      (quadraticConj_involutive (a i : F)))) :
    tateNakayamaH1CharEquiv J h2 a hindex (ConnectedComponents.mk p) α =
      tateNakayamaPairing (fun i ↦ dualNormOneFixedEquivSign (p.1 i))
        (h1LocalNormOnePiMulEquivSign h2 a hindex α) := by
  change tateNakayamaPairing (pi0DualUnitaryTorusEquiv (ConnectedComponents.mk p))
    (h1LocalNormOnePiMulEquivSign h2 a hindex α) = _
  congr 1

end LocalH1Duality

/-! #### Endoscopic Bipartitions and Kernel Duality -/

/-- The positive endoscopic index set `{i ∈ I | κ i = 1}` (first factor `U(n₁)`). -/
def endoscopicPosSet {I : Type*} (κ : I → ℤˣ) : Set I :=
  {i | κ i = 1}

/-- The negative endoscopic index set `{i ∈ I | κ i = -1}` (second factor `U(n₂)`). -/
def endoscopicNegSet {I : Type*} (κ : I → ℤˣ) : Set I :=
  {i | κ i = -1}

theorem endoscopicPosSet_def {I : Type*} (κ : I → ℤˣ) :
    endoscopicPosSet κ = {i | κ i = 1} := by rfl

theorem endoscopicNegSet_def {I : Type*} (κ : I → ℤˣ) :
    endoscopicNegSet κ = {i | κ i = -1} := by rfl

@[simp]
theorem mem_endoscopicPosSet_iff {I : Type*} {κ : I → ℤˣ} {i : I} :
    i ∈ endoscopicPosSet κ ↔ κ i = 1 := by rfl

@[simp]
theorem mem_endoscopicNegSet_iff {I : Type*} {κ : I → ℤˣ} {i : I} :
    i ∈ endoscopicNegSet κ ↔ κ i = -1 := by rfl

/-- Every endoscopic sign datum `κ : I → ℤˣ` bipartitions `I = I₁ ⊔ I₂`. -/
theorem endoscopic_bipartition {I : Type*} (κ : I → ℤˣ) :
    endoscopicPosSet κ ∪ endoscopicNegSet κ = Set.univ ∧
      Disjoint (endoscopicPosSet κ) (endoscopicNegSet κ) := by
  constructor
  · ext i
    simp only [Set.mem_union, mem_endoscopicPosSet_iff, mem_endoscopicNegSet_iff,
      Set.mem_univ, iff_true]
    exact Int.units_eq_one_or (κ i)
  · rw [Set.disjoint_left]
    intro i h1 h2
    rw [mem_endoscopicPosSet_iff] at h1
    rw [mem_endoscopicNegSet_iff] at h2
    have : (1 : ℤˣ) = -1 := h1.symm.trans h2
    exact absurd this (by decide)

theorem endoscopicPosSet_compl {I : Type*} (κ : I → ℤˣ) :
    (endoscopicPosSet κ)ᶜ = endoscopicNegSet κ := by
  ext i
  simp only [Set.mem_compl_iff, mem_endoscopicPosSet_iff, mem_endoscopicNegSet_iff]
  rcases Int.units_eq_one_or (κ i) with h | h <;> simp [h]

theorem endoscopicNegSet_compl {I : Type*} (κ : I → ℤˣ) :
    (endoscopicNegSet κ)ᶜ = endoscopicPosSet κ := by
  rw [← endoscopicPosSet_compl, compl_compl]

/-- Bijection `(I → ℤˣ) ≃ Set I` sending `κ` to its negative endoscopic set `{i | κ i = -1}`. -/
noncomputable def endoscopicBipartitionEquiv (I : Type*) : (I → ℤˣ) ≃ Set I := by
  classical
  exact
    { toFun := endoscopicNegSet
      invFun := fun S i ↦ if i ∈ S then -1 else 1
      left_inv := fun κ ↦ funext fun i ↦ by
        rcases Int.units_eq_one_or (κ i) with h | h <;> simp [h]
      right_inv := fun S ↦ by
        ext i
        by_cases hi : i ∈ S <;> simp [hi] }

@[simp]
theorem endoscopicBipartitionEquiv_apply {I : Type*} (κ : I → ℤˣ) :
    endoscopicBipartitionEquiv I κ = endoscopicNegSet κ := by rfl

/-- Rank partition identity `n₁ + n₂ = n` for an endoscopic bipartition `I = I₁ ⊔ I₂`
with factor-degree weights `d : I → ℕ`. -/
theorem endoscopic_rank_add {I : Type*} [Fintype I] (κ : I → ℤˣ) (d : I → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ κ i = 1), d i) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ κ i = -1), d i) = ∑ i : I, d i := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun i : I ↦ κ i = 1))
      (Finset.univ.filter (fun i : I ↦ κ i = -1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  rw [← Finset.sum_union hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Int.units_eq_one_or (κ i)

/-- The product-of-signs homomorphism `(I → ℤˣ) →* ℤˣ` corresponding to the determinant
map `H¹(F_v, T) → H¹(F_v, U(W))`. -/
def signProductHom (I : Type*) [Fintype I] : (I → ℤˣ) →* ℤˣ where
  toFun ε := ∏ i : I, ε i
  map_one' := by simp
  map_mul' ε₁ ε₂ := by simp [Finset.prod_mul_distrib]

@[simp]
theorem signProductHom_apply {I : Type*} [Fintype I] (ε : I → ℤˣ) :
    signProductHom I ε = ∏ i : I, ε i := by rfl

/-- Kernel subgroup `ker(H¹(F_v, T) → H¹(F_v, U(W))) ≃ {ε : I → ℤˣ | ∏ i, ε i = 1}`. -/
def unitaryCohomKernel (I : Type*) [Fintype I] : Subgroup (I → ℤˣ) :=
  (signProductHom I).ker

theorem unitaryCohomKernel_def (I : Type*) [Fintype I] :
    unitaryCohomKernel I = (signProductHom I).ker := by rfl

@[simp]
theorem mem_unitaryCohomKernel_iff {I : Type*} [Fintype I] {ε : I → ℤˣ} :
    ε ∈ unitaryCohomKernel I ↔ ∏ i : I, ε i = 1 := by rfl

/-- Canonical `Fintype` instance on `unitaryCohomKernel I` for finite `I`. -/
noncomputable instance instFintypeUnitaryCohomKernel {I : Type*} [Fintype I] :
    Fintype (unitaryCohomKernel I) :=
  Fintype.ofFinite _

/-- Diagonal inclusion `ℤˣ →* (I → ℤˣ)` corresponding to `π₀(Ĝ^Γ) → π₀(T̂^Γ)`. -/
def dualCenterDiagHom (I : Type*) : ℤˣ →* (I → ℤˣ) where
  toFun s := fun _ ↦ s
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem dualCenterDiagHom_apply {I : Type*} (s : ℤˣ) (i : I) :
    dualCenterDiagHom I s i = s := by rfl

/-- Image `π₀(Ĝ^Γ) ≤ π₀(T̂^Γ)` of the diagonal center in `I → ℤˣ`. -/
def dualCenterDiag (I : Type*) : Subgroup (I → ℤˣ) :=
  (dualCenterDiagHom I).range

theorem dualCenterDiag_def (I : Type*) :
    dualCenterDiag I = (dualCenterDiagHom I).range := by rfl

theorem mem_dualCenterDiag_iff {I : Type*} {κ : I → ℤˣ} :
    κ ∈ dualCenterDiag I ↔ ∃ s : ℤˣ, (fun _ ↦ s) = κ := by rfl

/-- Canonical `Fintype` instance on `(I → ℤˣ) ⧸ dualCenterDiag I` for finite `I`. -/
noncomputable instance instFintypeEndoscopicKappaQuot {I : Type*} [Fintype I] :
    Fintype ((I → ℤˣ) ⧸ dualCenterDiag I) :=
  Fintype.ofFinite _

/-- The diagonal center `π₀(Ĝ^Γ)` pairs trivially with `unitaryCohomKernel I`. -/
theorem tateNakayamaPairing_diag_mem_kernel {I : Type*} [Fintype I] (s : ℤˣ)
    {ε : I → ℤˣ} (hε : ε ∈ unitaryCohomKernel I) :
    tateNakayamaPairing (fun _ ↦ s) ε = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact tateNakayamaPairing_one_left ε
  · rw [tateNakayamaPairing_def]
    calc
      ∏ i : I, signPairing (-1) (ε i)
          = ∏ i : I, Units.map (Int.castRingHom ℂ).toMonoidHom (ε i) :=
            Finset.prod_congr rfl fun i _ ↦ signPairing_eq_intCast (ε i)
      _ = Units.map (Int.castRingHom ℂ).toMonoidHom (∏ i : I, ε i) :=
            (map_prod (Units.map (Int.castRingHom ℂ).toMonoidHom) ε Finset.univ).symm
      _ = 1 := by rw [mem_unitaryCohomKernel_iff.mp hε, map_one]

private def kernelDualRestrictionHom (I : Type*) [Fintype I] :
    (I → ℤˣ) →* (unitaryCohomKernel I →* ℂˣ) where
  toFun κ := (tateNakayamaChar κ).comp (unitaryCohomKernel I).subtype
  map_one' := by
    apply MonoidHom.ext
    intro ε
    exact tateNakayamaPairing_one_left ε.1
  map_mul' κ₁ κ₂ := by
    apply MonoidHom.ext
    intro ε
    exact tateNakayamaPairing_mul_left κ₁ κ₂ ε.1

private theorem mulSingle_mul_mulSingle_mem_kernel {I : Type*} [Fintype I] [DecidableEq I]
    {i₀ i : I} (_hi : i ≠ i₀) (s : ℤˣ) :
    Pi.mulSingle i₀ s * Pi.mulSingle i s ∈ unitaryCohomKernel I := by
  rw [mem_unitaryCohomKernel_iff]
  simp only [Pi.mul_apply]
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ j : I, Pi.mulSingle i₀ s j = s := by
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have h2 : ∏ j : I, Pi.mulSingle i s j = s := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1, h2]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private theorem ker_kernelDualRestrictionHom (I : Type*) [Fintype I] :
    (kernelDualRestrictionHom I).ker = dualCenterDiag I := by
  classical
  ext κ
  rw [MonoidHom.mem_ker, mem_dualCenterDiag_iff]
  constructor
  · intro hκ
    by_cases hI : Nonempty I
    · obtain ⟨i₀⟩ := hI
      refine ⟨κ i₀, funext fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; rfl
      · let g : unitaryCohomKernel I :=
          ⟨Pi.mulSingle i₀ (-1) * Pi.mulSingle i (-1),
            mulSingle_mul_mulSingle_mem_kernel hi (-1)⟩
        have hg : (kernelDualRestrictionHom I κ) g = 1 := by rw [hκ]; rfl
        change tateNakayamaPairing κ (Pi.mulSingle i₀ (-1) * Pi.mulSingle i (-1)) = 1 at hg
        rw [tateNakayamaPairing_mul_right, tateNakayamaPairing_single,
          tateNakayamaPairing_single, signPairing_neg_one_right, signPairing_neg_one_right,
          ← map_mul] at hg
        have hmul : κ i₀ * κ i = 1 := units_intCast_complex_injective (by simpa using hg)
        rcases Int.units_eq_one_or (κ i₀) with h0 | h0 <;>
          rcases Int.units_eq_one_or (κ i) with h1 | h1 <;>
          simp [h0, h1] at hmul ⊢
    · exact ⟨1, funext fun i ↦ (hI ⟨i⟩).elim⟩
  · rintro ⟨s, rfl⟩
    apply MonoidHom.ext
    rintro ⟨ε, hε⟩
    exact tateNakayamaPairing_diag_mem_kernel s hε

private theorem surjective_kernelDualRestrictionHom (I : Type*) [Fintype I] :
    Function.Surjective (kernelDualRestrictionHom I) := by
  classical
  intro χ
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let pairElem : (i : I) → i ≠ i₀ → ℤˣ → unitaryCohomKernel I :=
      fun i hi s ↦ ⟨Pi.mulSingle i₀ s * Pi.mulSingle i s,
        mulSingle_mul_mulSingle_mem_kernel hi s⟩
    let κ : I → ℤˣ := fun i ↦
      if hi : i = i₀ then 1
      else if χ (pairElem i hi (-1)) = -1 then -1 else 1
    refine ⟨κ, ?_⟩
    apply MonoidHom.ext
    intro ε
    have hdecomp : ε = ∏ x ∈ (Finset.univ.erase i₀).attach,
        pairElem x.1 (Finset.ne_of_mem_erase x.2) (ε.1 x.1) := by
      apply Subtype.ext
      change ε.1 = (unitaryCohomKernel I).subtype
        (∏ x ∈ (Finset.univ.erase i₀).attach,
          pairElem x.1 (Finset.ne_of_mem_erase x.2) (ε.1 x.1))
      rw [map_prod]
      funext j
      rw [Finset.prod_apply]
      by_cases hj : j = i₀
      · subst hj
        have hprod : (∏ x ∈ (Finset.univ.erase j).attach,
            ((unitaryCohomKernel I).subtype
              (pairElem x.1 (Finset.ne_of_mem_erase x.2) (ε.1 x.1))) j) =
            ∏ i ∈ Finset.univ.erase j, ε.1 i := by
          rw [← Finset.prod_attach (Finset.univ.erase j) (fun i ↦ ε.1 i)]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          have hne : j ≠ x.1 := (Finset.ne_of_mem_erase x.2).symm
          simp [pairElem, Pi.mulSingle_eq_of_ne hne]
        rw [hprod]
        have htot : (ε.1 j) * (∏ i ∈ Finset.univ.erase j, ε.1 i) = 1 := by
          rw [Finset.mul_prod_erase Finset.univ ε.1 (Finset.mem_univ j)]
          exact mem_unitaryCohomKernel_iff.mp ε.2
        have hj2 : ε.1 j * ε.1 j = 1 := by
          rcases Int.units_eq_one_or (ε.1 j) with h | h <;> simp [h]
        calc
          ε.1 j = ε.1 j * 1 := (mul_one _).symm
          _ = ε.1 j * (ε.1 j * ∏ i ∈ Finset.univ.erase j, ε.1 i) := by rw [htot]
          _ = (ε.1 j * ε.1 j) * ∏ i ∈ Finset.univ.erase j, ε.1 i := (mul_assoc _ _ _).symm
          _ = ∏ i ∈ Finset.univ.erase j, ε.1 i := by rw [hj2, one_mul]
      · have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [Finset.prod_eq_single ⟨j, hjmem⟩]
        · simp [pairElem, Pi.mulSingle_eq_of_ne hj]
        · intro x _ hx
          have hx1 : j ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
          simp [pairElem, Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hx1]
        · intro h
          exact absurd (Finset.mem_attach _ _) h
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hx : x.1 ≠ i₀ := Finset.ne_of_mem_erase x.2
    rcases Int.units_eq_one_or (ε.1 x.1) with h1 | hneg
    · have hpair1 : pairElem x.1 hx (ε.1 x.1) = 1 := by
        apply Subtype.ext; ext j; simp [pairElem, h1]
      rw [hpair1, map_one, map_one]
    · rw [hneg]
      change tateNakayamaPairing κ (Pi.mulSingle i₀ (-1) * Pi.mulSingle x.1 (-1)) =
        χ (pairElem x.1 hx (-1))
      rw [tateNakayamaPairing_mul_right, tateNakayamaPairing_single, tateNakayamaPairing_single]
      have hκ0 : κ i₀ = 1 := by simp [κ]
      rw [hκ0, signPairing_one_left, one_mul, signPairing_neg_one_right]
      have hκx : κ x.1 = if χ (pairElem x.1 hx (-1)) = -1 then -1 else 1 := by
        simp [κ, hx]
      rw [hκx]
      have hsq : (χ (pairElem x.1 hx (-1))) ^ 2 = 1 := by
        rw [← map_pow]
        have hp : (pairElem x.1 hx (-1)) ^ 2 = 1 := by
          apply Subtype.ext
          rw [Subgroup.coe_pow, sq]
          ext j
          rcases Int.units_eq_one_or ((pairElem x.1 hx (-1) : I → ℤˣ) j) with h | h <;> simp [h]
        rw [hp, map_one]
      rcases complexUnits_eq_one_or_neg_one_of_sq_eq_one hsq with hval | hval
      · have hne : (1 : ℂˣ) ≠ -1 := by
          intro hc
          have h := congrArg Units.val hc
          norm_num at h
        simp [hval, hne]
      · simp [hval]
  · refine ⟨1, ?_⟩
    apply MonoidHom.ext
    intro ε
    have hε1 : ε = 1 := Subtype.ext (funext fun i ↦ (hI ⟨i⟩).elim)
    rw [hε1, map_one, map_one]

/-- **Endoscopic Quotient Duality Theorem**:
`π₀(T̂^Γ) / π₀(Ĝ^Γ) ≃* Hom(ker(H¹(F_v, T) → H¹(F_v, U(W))), ℂˣ)`. -/
noncomputable def endoscopicKappaQuotEquivDualKernel (I : Type*) [Fintype I] :
    ((I → ℤˣ) ⧸ dualCenterDiag I) ≃* (unitaryCohomKernel I →* ℂˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kernelDualRestrictionHom I).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (kernelDualRestrictionHom I)
      (surjective_kernelDualRestrictionHom I))

@[simp]
theorem endoscopicKappaQuotEquivDualKernel_mk {I : Type*} [Fintype I]
    (κ : I → ℤˣ) (ε : unitaryCohomKernel I) :
    endoscopicKappaQuotEquivDualKernel I (QuotientGroup.mk κ) ε =
      tateNakayamaPairing κ ε.1 := by
  rfl

/-- For `1 ≤ r`, `|ker(H¹(F_v, T) → H¹(F_v, U(W)))| = 2 ^ (r - 1)`. -/
theorem card_unitaryCohomKernel_fin {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (unitaryCohomKernel (Fin r)) = 2 ^ (r - 1) := by
  classical
  have hsurj : Function.Surjective (signProductHom (Fin r)) := fun s ↦ by
    refine ⟨Pi.mulSingle ⟨0, hr⟩ s, ?_⟩
    rw [signProductHom_apply, Finset.prod_eq_single ⟨0, hr⟩]
    · simp
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  let e : ((Fin r → ℤˣ) ⧸ unitaryCohomKernel (Fin r)) ≃* ℤˣ :=
    QuotientGroup.quotientKerEquivOfSurjective (signProductHom (Fin r)) hsurj
  have hq : Fintype.card ((Fin r → ℤˣ) ⧸ unitaryCohomKernel (Fin r)) = 2 := by
    rw [Fintype.card_congr e.toEquiv]
    decide
  have htot : Fintype.card (Fin r → ℤˣ) = 2 ^ r := by
    have h2 : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, Fintype.card_fin, h2]
  have hlag := Subgroup.card_mul_index (unitaryCohomKernel (Fin r))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card, hq, htot] at hlag
  have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  omega

/-- For `1 ≤ r`, `|π₀(T̂^Γ) / π₀(Ĝ^Γ)| = 2 ^ (r - 1)`. -/
theorem card_endoscopicKappaQuot_fin {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card ((Fin r → ℤˣ) ⧸ dualCenterDiag (Fin r)) = 2 ^ (r - 1) := by
  classical
  have hinj : Function.Injective (dualCenterDiagHom (Fin r)) := fun s₁ s₂ h ↦
    congrFun h ⟨0, hr⟩
  let e : ℤˣ ≃* dualCenterDiag (Fin r) :=
    MulEquiv.ofBijective (dualCenterDiagHom (Fin r)).rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
        (dualCenterDiagHom (Fin r)).rangeRestrict_surjective⟩
  have hc : Fintype.card (dualCenterDiag (Fin r)) = 2 := by
    rw [← Fintype.card_congr e.toEquiv]
    decide
  have htot : Fintype.card (Fin r → ℤˣ) = 2 ^ r := by
    have h2 : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, Fintype.card_fin, h2]
  have hlag := Subgroup.card_mul_index (dualCenterDiag (Fin r))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card, hc, htot] at hlag
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ, mul_comm]
  omega

end TateNakayamaDuality

/-! ### Part 3: Global Kottwitz–Tate–Nakayama Product Formula and Hasse Obstruction -/

section GlobalKottwitzProductFormula

open NumberField IsDedekindDomain

/-- Finite-place local cohomological invariant `ε_v ∈ (I → ℤˣ)` given by componentwise
Hilbert symbols `(d_i, a_i)_v` at a finite place `v` of a number field `K`. -/
noncomputable def globalLocalInvFinite {K : Type*} [Field K] [NumberField K] {I : Type*}
    (d a : I → Kˣ) (v : HeightOneSpectrum (𝓞 K)) : I → ℤˣ :=
  fun i ↦ TauCeti.hilbertSymbol (v.unitAtFinitePlace (d i)) (v.unitAtFinitePlace (a i))

theorem globalLocalInvFinite_def {K : Type*} [Field K] [NumberField K] {I : Type*}
    (d a : I → Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    globalLocalInvFinite d a v =
      fun i ↦ TauCeti.hilbertSymbol (v.unitAtFinitePlace (d i)) (v.unitAtFinitePlace (a i)) := by
  rfl

@[simp]
theorem globalLocalInvFinite_apply {K : Type*} [Field K] [NumberField K] {I : Type*}
    (d a : I → Kˣ) (v : HeightOneSpectrum (𝓞 K)) (i : I) :
    globalLocalInvFinite d a v i =
      TauCeti.hilbertSymbol (v.unitAtFinitePlace (d i)) (v.unitAtFinitePlace (a i)) := by
  rfl

/-- Real-place local cohomological invariant `ε_w ∈ (I → ℤˣ)` given by componentwise
real Hilbert symbols `(d_i, a_i)_w` at a real infinite place `w` of a number field `K`. -/
noncomputable def globalLocalInvReal {K : Type*} [Field K] {I : Type*}
    (d a : I → Kˣ) (w : {w : NumberField.InfinitePlace K // w.IsReal}) : I → ℤˣ :=
  fun i ↦ TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (d i))
    (TauCeti.unitAtRealPlace w (a i))

theorem globalLocalInvReal_def {K : Type*} [Field K] {I : Type*}
    (d a : I → Kˣ) (w : {w : NumberField.InfinitePlace K // w.IsReal}) :
    globalLocalInvReal d a w =
      fun i ↦ TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (d i))
        (TauCeti.unitAtRealPlace w (a i)) := by
  rfl

@[simp]
theorem globalLocalInvReal_apply {K : Type*} [Field K] {I : Type*}
    (d a : I → Kˣ) (w : {w : NumberField.InfinitePlace K // w.IsReal}) (i : I) :
    globalLocalInvReal d a w i =
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (d i))
        (TauCeti.unitAtRealPlace w (a i)) := by
  rfl

private theorem hasFiniteMulSupport_signPairing_comp {α : Type*} (s : ℤˣ) {f : α → ℤˣ}
    (hf : Function.HasFiniteMulSupport f) :
    Function.HasFiniteMulSupport (fun a ↦ signPairing s (f a)) := by
  refine hf.subset fun a ha ↦ ?_
  intro hfa
  apply ha
  simp [hfa]

/-- Finite multiplicative support of `v ↦ ⟨κ, ε_v(d, a)⟩` over finite places of `K`. -/
theorem hasFiniteMulSupport_tateNakayamaPairing_globalLocalInvFinite
    {K : Type*} [Field K] [NumberField K] {I : Type*} [Fintype I]
    (κ : I → ℤˣ) (d a : I → Kˣ) :
    Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ tateNakayamaPairing κ (globalLocalInvFinite d a v)) := by
  have hcomp : ∀ i : I, Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ signPairing (κ i) (globalLocalInvFinite d a v i)) :=
    fun i ↦ hasFiniteMulSupport_signPairing_comp (κ i)
      (TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (d i) (a i))
  refine (Set.Finite.biUnion (Finset.finite_toSet Finset.univ)
    fun i _ ↦ hcomp i).subset fun v hv ↦ ?_
  by_contra hnot
  apply hv
  change tateNakayamaPairing κ (globalLocalInvFinite d a v) = 1
  rw [tateNakayamaPairing_def]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  by_contra hne
  exact hnot (Set.mem_biUnion hi hne)

/-- **Global Kottwitz–Tate–Nakayama Product Formula** over an arbitrary number field `K`:
`(∏ᶠ v, ⟨κ, ε_v(d, a)⟩) * (∏ᶠ w real, ⟨κ, ε_w(d, a)⟩) = 1`. -/
theorem global_kottwitz_tateNakayama_productFormula
    {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I]
    (κ : I → ℤˣ) (d a : I → Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), tateNakayamaPairing κ (globalLocalInvFinite d a v)) *
      (∏ᶠ w : {w : NumberField.InfinitePlace K // w.IsReal},
        tateNakayamaPairing κ (globalLocalInvReal d a w)) = 1 := by
  classical
  have hsupp : ∀ i ∈ (Finset.univ : Finset I), Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) ↦ signPairing (κ i) (globalLocalInvFinite d a v i)) :=
    fun i _ ↦ hasFiniteMulSupport_signPairing_comp (κ i)
      (TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (d i) (a i))
  rw [finprod_eq_prod_of_fintype (fun w : {w : NumberField.InfinitePlace K // w.IsReal} ↦
    tateNakayamaPairing κ (globalLocalInvReal d a w))]
  simp_rw [tateNakayamaPairing_def]
  rw [finprod_prod_comm Finset.univ _ hsupp, Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rcases Int.units_eq_one_or (κ i) with hκ | hκ
  · simp [hκ]
  · simp_rw [hκ, signPairing_eq_intCast, globalLocalInvFinite_apply, globalLocalInvReal_apply]
    have hfin := TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace (d i) (a i)
    rw [← MonoidHom.map_finprod (Units.map (Int.castRingHom ℂ).toMonoidHom) hfin,
      ← map_prod (Units.map (Int.castRingHom ℂ).toMonoidHom),
      ← map_mul (Units.map (Int.castRingHom ℂ).toMonoidHom),
      TauCeti.hilbertSymbol_productFormula (d i) (a i), map_one]

/-- `p`-adic local cohomological invariant `ε_ℓ ∈ (I → ℤˣ)` over `ℚ` at a prime `ℓ`. -/
noncomputable def ratLocalInvPadic {I : Type*} (d a : I → ℚˣ) (ℓ : Nat.Primes) : I → ℤˣ :=
  fun i ↦ TauCeti.hilbertSymbol
    (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (d i))
    (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (a i))

theorem ratLocalInvPadic_def {I : Type*} (d a : I → ℚˣ) (ℓ : Nat.Primes) :
    ratLocalInvPadic d a ℓ = fun i ↦ TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (d i))
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (a i)) := by
  rfl

@[simp]
theorem ratLocalInvPadic_apply {I : Type*} (d a : I → ℚˣ) (ℓ : Nat.Primes) (i : I) :
    ratLocalInvPadic d a ℓ i = TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (d i))
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (a i)) := by
  rfl

/-- Real archimedean local cohomological invariant `ε_∞ ∈ (I → ℤˣ)` over `ℚ`. -/
noncomputable def ratLocalInvReal {I : Type*} (d a : I → ℚˣ) : I → ℤˣ :=
  fun i ↦ TauCeti.hilbertSymbol
    (Units.map (algebraMap ℚ ℝ).toMonoidHom (d i))
    (Units.map (algebraMap ℚ ℝ).toMonoidHom (a i))

theorem ratLocalInvReal_def {I : Type*} (d a : I → ℚˣ) :
    ratLocalInvReal d a = fun i ↦ TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℝ).toMonoidHom (d i))
      (Units.map (algebraMap ℚ ℝ).toMonoidHom (a i)) := by
  rfl

@[simp]
theorem ratLocalInvReal_apply {I : Type*} (d a : I → ℚˣ) (i : I) :
    ratLocalInvReal d a i = TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℝ).toMonoidHom (d i))
      (Units.map (algebraMap ℚ ℝ).toMonoidHom (a i)) := by
  rfl

/-- Finite multiplicative support of `ℓ ↦ (d, a)_ℓ` over primes `ℓ`. -/
theorem hasFiniteMulSupport_hilbertSymbol_padic (d a : ℚˣ) :
    Function.HasFiniteMulSupport (fun ℓ : Nat.Primes ↦
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom d)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)) := by
  have hfin := TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace d a
  have hsub : Function.mulSupport (fun ℓ : Nat.Primes ↦
      TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom d)
        (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom a)) =
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⁻¹'
        Function.mulSupport (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
          TauCeti.hilbertSymbol (v.unitAtFinitePlace d) (v.unitAtFinitePlace a)) := by
    ext ℓ
    simp only [Function.mem_mulSupport, Set.mem_preimage,
      TauCeti.hilbertSymbol_unitAtFinitePlace_rat]
  rw [Function.HasFiniteMulSupport, hsub]
  exact hfin.preimage (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective.injOn

/-- Finite multiplicative support of `ℓ ↦ ⟨κ, ε_ℓ(d, a)⟩` over primes `ℓ`. -/
theorem hasFiniteMulSupport_tateNakayamaPairing_ratLocalInvPadic
    {I : Type*} [Fintype I] (κ : I → ℤˣ) (d a : I → ℚˣ) :
    Function.HasFiniteMulSupport
      (fun ℓ : Nat.Primes ↦ tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) := by
  have hcomp : ∀ i : I, Function.HasFiniteMulSupport
      (fun ℓ : Nat.Primes ↦ signPairing (κ i) (ratLocalInvPadic d a ℓ i)) :=
    fun i ↦ hasFiniteMulSupport_signPairing_comp (κ i)
      (hasFiniteMulSupport_hilbertSymbol_padic (d i) (a i))
  refine (Set.Finite.biUnion (Finset.finite_toSet Finset.univ)
    fun i _ ↦ hcomp i).subset fun ℓ hℓ ↦ ?_
  by_contra hnot
  apply hℓ
  change tateNakayamaPairing κ (ratLocalInvPadic d a ℓ) = 1
  rw [tateNakayamaPairing_def]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  by_contra hne
  exact hnot (Set.mem_biUnion hi hne)

/-- **Global Kottwitz–Tate–Nakayama Product Formula over `ℚ`**:
`(∏ᶠ ℓ prime, ⟨κ, ε_ℓ(d, a)⟩) * ⟨κ, ε_∞(d, a)⟩ = 1`. -/
theorem rat_kottwitz_tateNakayama_productFormula
    {I : Type*} [Fintype I] (κ : I → ℤˣ) (d a : I → ℚˣ) :
    (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) *
      tateNakayamaPairing κ (ratLocalInvReal d a) = 1 := by
  have hsupp : ∀ i ∈ (Finset.univ : Finset I), Function.HasFiniteMulSupport
      (fun ℓ : Nat.Primes ↦ signPairing (κ i) (ratLocalInvPadic d a ℓ i)) :=
    fun i _ ↦ hasFiniteMulSupport_signPairing_comp (κ i)
      (hasFiniteMulSupport_hilbertSymbol_padic (d i) (a i))
  simp_rw [tateNakayamaPairing_def]
  rw [finprod_prod_comm Finset.univ _ hsupp, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rcases Int.units_eq_one_or (κ i) with hκ | hκ
  · simp [hκ]
  · simp_rw [hκ, signPairing_eq_intCast, ratLocalInvPadic_apply, ratLocalInvReal_apply]
    have hfin := hasFiniteMulSupport_hilbertSymbol_padic (d i) (a i)
    rw [← MonoidHom.map_finprod (Units.map (Int.castRingHom ℂ).toMonoidHom) hfin,
      ← map_mul (Units.map (Int.castRingHom ℂ).toMonoidHom)]
    rw [TauCeti.finprod_hilbertSymbol_padic_mul_hilbertSymbol_real_eq_one (d i) (a i), map_one]

/-- **Adelic Hasse Obstruction Theorem** over any number field `K`: if an adelic family
of local invariants `(ε_fin, ε_real)` has nontrivial Kottwitz product against some `κ`,
no global tuple `a : I → Kˣ` realizes `(ε_fin, ε_real)`. -/
theorem not_exists_global_of_kottwitz_product_ne_one
    {K : Type*} [Field K] [NumberField K]
    {I : Type*} [Fintype I]
    (d : I → Kˣ)
    (ε_fin : HeightOneSpectrum (𝓞 K) → (I → ℤˣ))
    (ε_real : {w : NumberField.InfinitePlace K // w.IsReal} → (I → ℤˣ))
    (hobs : ∃ κ : I → ℤˣ,
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), tateNakayamaPairing κ (ε_fin v)) *
        (∏ᶠ w : {w : NumberField.InfinitePlace K // w.IsReal},
          tateNakayamaPairing κ (ε_real w)) ≠ 1) :
    ¬ ∃ a : I → Kˣ,
      (∀ v, globalLocalInvFinite d a v = ε_fin v) ∧
        (∀ w, globalLocalInvReal d a w = ε_real w) := by
  rintro ⟨a, hfin, hreal⟩
  obtain ⟨κ, hκ⟩ := hobs
  apply hκ
  have h1 : (fun v ↦ tateNakayamaPairing κ (ε_fin v)) =
      (fun v ↦ tateNakayamaPairing κ (globalLocalInvFinite d a v)) :=
    funext fun v ↦ by rw [hfin v]
  have h2 : (fun w ↦ tateNakayamaPairing κ (ε_real w)) =
      (fun w ↦ tateNakayamaPairing κ (globalLocalInvReal d a w)) :=
    funext fun w ↦ by rw [hreal w]
  rw [h1, h2]
  exact global_kottwitz_tateNakayama_productFormula κ d a

/-- **Adelic Hasse Obstruction Theorem over `ℚ`**. -/
theorem not_exists_rat_of_kottwitz_product_ne_one
    {I : Type*} [Fintype I]
    (d : I → ℚˣ)
    (ε_fin : Nat.Primes → (I → ℤˣ))
    (ε_real : I → ℤˣ)
    (hobs : ∃ κ : I → ℤˣ,
      (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ε_fin ℓ)) *
        tateNakayamaPairing κ ε_real ≠ 1) :
    ¬ ∃ a : I → ℚˣ,
      (∀ ℓ, ratLocalInvPadic d a ℓ = ε_fin ℓ) ∧ ratLocalInvReal d a = ε_real := by
  rintro ⟨a, hfin, hreal⟩
  obtain ⟨κ, hκ⟩ := hobs
  apply hκ
  have h1 : (fun ℓ ↦ tateNakayamaPairing κ (ε_fin ℓ)) =
      (fun ℓ ↦ tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) :=
    funext fun ℓ ↦ by rw [hfin ℓ]
  rw [h1, ← hreal]
  exact rat_kottwitz_tateNakayama_productFormula κ d a

end GlobalKottwitzProductFormula

/-! ### Part 4: Concrete Global Reciprocity and Hasse Obstruction Witnesses -/

section ConcreteWitnesses

private theorem hilbertSymbol_neg_one_neg_one_padic_of_ne_two (ℓ : Nat.Primes)
    (hℓ : (ℓ : ℕ) ≠ 2) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (-1 : ℚˣ))
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (-1 : ℚˣ)) = 1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have h2 := Padic.isUnit_two_integerRing (p := (ℓ : ℕ)) hℓ
  have hres := TauCeti.hilbertSymbol_units_map_eq_one (K := ℚ_[ℓ]) h2 (-1) (-1)
  have heq : Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom (-1 : ℚˣ) =
      Units.map (algebraMap (ValuativeRel.valuation ℚ_[ℓ]).integer ℚ_[ℓ]).toMonoidHom (-1) :=
    Units.ext (by simp)
  rw [heq]
  exact hres

/-- **Concrete Global Reciprocity Witness over `ℚ`**: for `d = ![-1, -1]`, `a = ![-1, 1]`,
and `κ = ![-1, 1]`, the Tate–Nakayama pairing is `-1` at `∞`, `1` at every odd prime `ℓ ≠ 2`,
`-1` at `ℓ = 2`, and their global product is `(-1) * (-1) = 1`. -/
private theorem witness_global_reciprocity_rat :
    let d : Fin 2 → ℚˣ := ![-1, -1]
    let a : Fin 2 → ℚˣ := ![-1, 1]
    let κ : Fin 2 → ℤˣ := ![-1, 1]
    tateNakayamaPairing κ (ratLocalInvReal d a) = -1 ∧
      (∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 → tateNakayamaPairing κ (ratLocalInvPadic d a ℓ) = 1) ∧
      tateNakayamaPairing κ (ratLocalInvPadic d a ⟨2, Nat.prime_two⟩) = -1 ∧
      (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) *
        tateNakayamaPairing κ (ratLocalInvReal d a) = 1 := by
  intro d a κ
  have hreal : tateNakayamaPairing κ (ratLocalInvReal d a) = -1 := by
    rw [tateNakayamaPairing_def, Fin.prod_univ_two]
    simp only [d, a, κ, ratLocalInvReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      signPairing_one_left, mul_one]
    have hsym : TauCeti.hilbertSymbol
        (Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ))
        (Units.map (algebraMap ℚ ℝ).toMonoidHom (-1 : ℚˣ)) = -1 := by
      rw [TauCeti.hilbertSymbol_real_eq_neg_one_iff]
      simp
    rw [hsym, signPairing_neg_one_neg_one]
  have hodd : ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 →
      tateNakayamaPairing κ (ratLocalInvPadic d a ℓ) = 1 := by
    intro ℓ hℓ
    rw [tateNakayamaPairing_def, Fin.prod_univ_two]
    simp only [d, a, κ, ratLocalInvPadic_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      signPairing_one_left, mul_one]
    rw [hilbertSymbol_neg_one_neg_one_padic_of_ne_two ℓ hℓ, signPairing_one_right]
  have hprod : (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) *
      tateNakayamaPairing κ (ratLocalInvReal d a) = 1 :=
    rat_kottwitz_tateNakayama_productFormula κ d a
  have htwo : tateNakayamaPairing κ (ratLocalInvPadic d a ⟨2, Nat.prime_two⟩) = -1 := by
    have hfp : (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ratLocalInvPadic d a ℓ)) =
        tateNakayamaPairing κ (ratLocalInvPadic d a ⟨2, Nat.prime_two⟩) := by
      rw [finprod_eq_single _ ⟨2, Nat.prime_two⟩]
      intro ℓ hℓ
      exact hodd ℓ (fun h ↦ hℓ (Subtype.ext h))
    rw [hfp, hreal] at hprod
    have := congrArg (· * (-1 : ℂˣ)) hprod
    simpa [mul_assoc] using this
  exact ⟨hreal, hodd, htwo, hprod⟩

/-- **Concrete Adelic Hasse Obstruction Witness over `ℚ`**: the adelic invariant family
trivial at every prime `ℓ` and equal to `![-1, 1]` at `∞` has Kottwitz product `-1 ≠ 1`
against `κ = ![-1, 1]`, and therefore is not realized by any global `a : Fin 2 → ℚˣ`. -/
private theorem witness_global_hasse_obstruction_rat :
    let d : Fin 2 → ℚˣ := ![-1, -1]
    let ε_fin : Nat.Primes → Fin 2 → ℤˣ := fun _ _ ↦ 1
    let ε_real : Fin 2 → ℤˣ := ![-1, 1]
    let κ : Fin 2 → ℤˣ := ![-1, 1]
    (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ε_fin ℓ)) *
        tateNakayamaPairing κ ε_real = -1 ∧
      ¬ ∃ a : Fin 2 → ℚˣ,
        (∀ ℓ, ratLocalInvPadic d a ℓ = ε_fin ℓ) ∧ ratLocalInvReal d a = ε_real := by
  intro d ε_fin ε_real κ
  have hval : (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ε_fin ℓ)) *
      tateNakayamaPairing κ ε_real = -1 := by
    have hfin : (∏ᶠ ℓ : Nat.Primes, tateNakayamaPairing κ (ε_fin ℓ)) = 1 := by
      have h1 : (fun ℓ : Nat.Primes ↦ tateNakayamaPairing κ (ε_fin ℓ)) = fun _ ↦ 1 :=
        funext fun _ ↦ tateNakayamaPairing_one_right κ
      rw [h1, finprod_one]
    have hre : tateNakayamaPairing κ ε_real = -1 := by
      rw [tateNakayamaPairing_def, Fin.prod_univ_two]
      simp [κ, ε_real]
    rw [hfin, one_mul, hre]
  refine ⟨hval, not_exists_rat_of_kottwitz_product_ne_one d ε_fin ε_real ⟨κ, ?_⟩⟩
  rw [hval]
  intro hc
  have h := congrArg Units.val hc
  norm_num at h

end ConcreteWitnesses

end PaperLib.UnitaryEndoscopy
