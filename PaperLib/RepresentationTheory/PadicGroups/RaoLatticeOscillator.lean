module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
/-!
# Rao Lattice Realization of the Local Oscillator Representation
Trace-symplectic modules, Heisenberg groups, self-dual lattices, compactly induced lattice
oscillator models, canonical inter-lattice and Schrodinger intertwiners, Maslov triple cocycles,
and unramified symplectic vacuum stabilization (R. Ranga Rao, Trans. Amer. Math. Soc. 337 (1993),
445-485; S. S. Kudla, Israel J. Math. 87 (1994), 361-401; M. Harris, S. S. Kudla, and W. J. Sweet,
J. Amer. Math. Soc. 9 (1996), 941-1004).
-/

@[expose] public section
open scoped BigOperators
namespace RepresentationTheory.PadicGroups.RaoLatticeOscillator
/-! ### Section 1: Unramified odd quadratic parameters and trace-symplectic pairing -/
/-- Arithmetic rank and residue parameters `(p, q_v, m, r)` for an unramified dual pair. -/
@[scoped ext] structure UnramifiedQuadParam where
  /-- Underlying odd residue prime `p`. -/
  resPrime : ℕ
  /-- Residue field cardinality `q_v`. -/
  resCard : ℕ
  /-- Hermitian rank `m`. -/
  hermRank : ℕ
  /-- Skew-Hermitian or symplectic half-rank `r`. -/
  skewRank : ℕ
/-- Lagrangian half-rank `m * r` attached to `P`. -/
def lagrRank (P : UnramifiedQuadParam) : ℕ := P.hermRank * P.skewRank
/-- Total symplectic module rank `2 * m * r` attached to `P`. -/
def sympRank (P : UnramifiedQuadParam) : ℕ := 2 * P.hermRank * P.skewRank
/-- The symplectic rank of any parameter tuple is even and equals `2 * lagrRank P`. -/
theorem even_sympRank (P : UnramifiedQuadParam) : sympRank P = 2 * lagrRank P ∧ Even (sympRank P) :=
    ⟨Nat.mul_assoc 2 _ _, lagrRank P, by simp [sympRank, lagrRank, two_mul, add_mul]⟩
/-- Unramified odd-residue conditions: odd prime `p`, odd `q_v > 1`, and positive `m * r > 0`. -/
def IsUnramifiedQuad (P : UnramifiedQuadParam) : Prop := Nat.Prime P.resPrime ∧ Odd P.resPrime ∧ 1 <
    P.resCard ∧ Odd P.resCard ∧ 0 < P.hermRank * P.skewRank
/-- Non-dyadic prime `p ≠ 2`, positive ranks `1 ≤ m, r`, `0 < 2 * m * r`, and `0 < (q_v : ℝ)`. -/
theorem oddQuad_pos_and_ne_two {P : UnramifiedQuadParam} (hP : IsUnramifiedQuad P) : P.resPrime ≠ 2
    ∧ 1 ≤ P.hermRank ∧ 1 ≤ P.skewRank ∧ 0 < sympRank P ∧ 0 < (P.resCard : ℝ) := by
  refine ⟨fun hEq ↦ ?_, Nat.pos_of_mul_pos_right hP.2.2.2.2, Nat.pos_of_mul_pos_left hP.2.2.2.2,
    (even_sympRank P).1.symm ▸ Nat.mul_pos (by decide) hP.2.2.2.2, Nat.cast_pos.mpr (lt_trans
    zero_lt_one hP.2.2.1)⟩
  rcases hP.2.1 with ⟨k, hk⟩
  omega
/-- Explicit `Invertible (2 : ZMod N)` from oddness of `N`. -/
@[instance_reducible] def invTwoOdd (N : ℕ) (hOdd : Odd N) : Invertible (2 : ZMod N) := by
  refine invertibleOfCoprime (p := N) ?_
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rcases hOdd with ⟨k, rfl⟩
  omega
/-- Explicit `Invertible (2 : ZMod p)` for any odd prime `p ≠ 2`. -/
@[instance_reducible]
def invTwoPrime (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) : Invertible (2 : ZMod p) := invTwoOdd p
    ((Fact.out : Nat.Prime p).odd_of_ne_two hp)
/-- Diagonal Hermitian and skew Gram weights defining a trace-symplectic pairing. -/
@[scoped ext] structure TraceSympGram (m r : ℕ) (R : Type*) where
  /-- Diagonal Hermitian weight entries indexed by `Fin m`. -/
  hermWeight : Fin m → R
  /-- Diagonal skew weight entries indexed by `Fin r`. -/
  skewWeight : Fin r → R
/-- Nonsingularity of a Gram weight pair: all Hermitian and skew diagonal entries are units. -/
def IsNonsingGram {m r : ℕ} {R : Type*} [CommRing R] (G : TraceSympGram m r R) : Prop := (∀ i : Fin
    m, IsUnit (G.hermWeight i)) ∧ ∀ j : Fin r, IsUnit (G.skewWeight j)
/-- Weighted bilinear trace pairing between complementary Lagrangian blocks `Fin m × Fin r → R`. -/
def traceLagPair {m r : ℕ} {R : Type*} [CommRing R] (G : TraceSympGram m r R) : (Fin m × Fin r → R)
    →ₗ[R] (Fin m × Fin r → R) →ₗ[R] R := LinearMap.mk₂ R (fun x y ↦ ∑ u : Fin m × Fin r,
    G.hermWeight u.1 * G.skewWeight u.2 * x u * y u) (fun _ _ _ ↦ by simp [mul_add, add_mul,
    Finset.sum_add_distrib]) (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_assoc, mul_left_comm]) (fun _
    _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]) (fun _ _ _ ↦ by simp [Finset.mul_sum,
    mul_assoc, mul_left_comm])
section PolarizedPair
variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y]
/-- Symplectic form constructed from any bilinear pairing `β : X →ₗ[R] Y →ₗ[R] R` on `X × Y`. -/
def polarizedSympForm (β : X →ₗ[R] Y →ₗ[R] R) : LinearMap.BilinForm R (X × Y) := LinearMap.mk₂ R
    (fun w₁ w₂ ↦ β w₁.1 w₂.2 - β w₂.1 w₁.2) (fun _ _ _ ↦ by simp [sub_add_sub_comm]) (fun _ _ _ ↦ by
    simp [mul_sub]) (fun _ _ _ ↦ by simp [sub_add_sub_comm]) (fun _ _ _ ↦ by simp [mul_sub])
/-- Evaluation of `polarizedSympForm` on pairs `(x₁, y₁)` and `(x₂, y₂)`. -/
@[scoped simp] theorem polarizedSympForm_apply (β : X →ₗ[R] Y →ₗ[R] R) (w₁ w₂ : X × Y) :
    polarizedSympForm β w₁ w₂ = β w₁.1 w₂.2 - β w₂.1 w₁.2 := rfl
/-- Every polarized bilinear pairing induces an alternating form on `X × Y`. -/
theorem isAlt_polarizedSympForm (β : X →ₗ[R] Y →ₗ[R] R) : (polarizedSympForm β).IsAlt := fun w ↦
    sub_self (β w.1 w.2)
end PolarizedPair
section TraceSymp
variable {m r : ℕ} {R : Type*} [CommRing R]
/-- Alternating trace-symplectic bilinear form attached to `G : TraceSympGram m r R`. -/
def traceSympForm (G : TraceSympGram m r R) : LinearMap.BilinForm R ((Fin m × Fin r → R) × (Fin m ×
    Fin r → R)) := polarizedSympForm (traceLagPair G)
/-- Explicit sum formula for `traceSympForm G`. -/
theorem traceSympForm_apply (G : TraceSympGram m r R) (w₁ w₂ : (Fin m × Fin r → R) × (Fin m × Fin r
    → R)) : traceSympForm G w₁ w₂ = (∑ u : Fin m × Fin r, G.hermWeight u.1 * G.skewWeight u.2 * w₁.1
    u * w₂.2 u) - ∑ u : Fin m × Fin r, G.hermWeight u.1 * G.skewWeight u.2 * w₂.1 u * w₁.2 u := rfl
/-- The Gram-weighted trace-symplectic pairing is alternating. -/
theorem isAlt_traceSympForm (G : TraceSympGram m r R) : (traceSympForm G).IsAlt :=
    isAlt_polarizedSympForm (traceLagPair G)
/-- Nondegeneracy (left-separating property) of `traceSympForm G` when `G` is nonsingular. -/
theorem nondegen_traceSympForm (G : TraceSympGram m r R) (hG : IsNonsingGram G) (w₁ : (Fin m × Fin r
    → R) × (Fin m × Fin r → R)) (hZero : ∀ w₂, traceSympForm G w₁ w₂ = 0) : w₁ = 0 := by
  classical
  ext u
  · exact ((hG.1 u.1).mul (hG.2 u.2)).mul_right_eq_zero.mp (by
      simpa [traceSympForm_apply, mul_ite] using hZero (0, fun v ↦ if v = u then 1 else 0))
  · exact ((hG.1 u.1).mul (hG.2 u.2)).mul_right_eq_zero.mp (neg_eq_zero.mp (by
      simpa [traceSympForm_apply, mul_ite, ite_mul] using hZero ((fun v ↦ if v = u then 1 else 0),
        0)))
end TraceSymp
/-- Cardinality of the finite trace-symplectic module over a finite ring `R`. -/
theorem natCard_traceSymp {m r : ℕ} (R : Type*) [Finite R] : Nat.card ((Fin m × Fin r → R) × (Fin m
    × Fin r → R)) = Nat.card R ^ (2 * m * r) := by
  cases nonempty_fintype R
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, two_mul, add_mul]
/-! ### Section 2: Heisenberg group, center, commutator, and central character -/
/-- Element `(vec, central)` of the Heisenberg group attached to a bilinear form `ω` on `W`. -/
@[scoped ext]
structure Heisenberg {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] (ω :
    LinearMap.BilinForm R W) where
  /-- Symplectic vector coordinate in `W`. -/
  vec : W
  /-- Central scalar coordinate in `R`. -/
  central : R
/-- Unitarity predicate `star (ψ r) * ψ r = 1` for an additive character `ψ : AddChar R ℂ`. -/
def IsUnitaryChar {R : Type*} [AddCommGroup R] (ψ : AddChar R ℂ) : Prop := ∀ r : R, star (ψ r) * ψ r
    = 1
/-- Faithfulness predicate `Function.Injective ψ` for an additive character `ψ : AddChar R ℂ`. -/
def IsFaithfulChar {R : Type*} [AddCommGroup R] (ψ : AddChar R ℂ) : Prop := Function.Injective ψ
private theorem addChar_ne_zero {R : Type*} [AddCommGroup R] (ψ : AddChar R ℂ) (r : R) : ψ r ≠ 0 :=
    fun h0 ↦ zero_ne_one (by
  simpa [h0] using (ψ.map_add_eq_mul r (-r)).symm.trans (by simp))
private theorem star_of_unitary {R : Type*} [AddCommGroup R] {ψ : AddChar R ℂ} (hψ : IsUnitaryChar
    ψ) (r : R) : star (ψ r) = ψ (-r) := by
  have hInv : ψ (-r) * ψ r = 1 := by rw [← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one]
  exact mul_right_cancel₀ (addChar_ne_zero ψ r) ((hψ r).trans hInv.symm)
/-- The standard additive character `ZMod.stdAddChar` on `ZMod N` is unitary. -/
theorem isUnitary_stdAddChar (N : ℕ) [NeZero N] : IsUnitaryChar (ZMod.stdAddChar (N := N)) := fun r
    ↦ by
  rw [ZMod.stdAddChar_apply, mul_comm, RCLike.star_def, Complex.mul_conj',
    mem_sphere_zero_iff_norm.mp (ZMod.toCircle r).2]
  norm_num
/-- The standard additive character `ZMod.stdAddChar` on `ZMod N` is faithful (injective). -/
theorem isFaithful_stdAddChar (N : ℕ) [NeZero N] : IsFaithfulChar (ZMod.stdAddChar (N := N)) :=
    ZMod.injective_stdAddChar
/-- Multiplicative unit lift of an additive character `ψ : AddChar R ℂ` at `r : R`. -/
noncomputable def addCharUnit {R : Type*} [AddCommGroup R] (ψ : AddChar R ℂ) (r : R) : ℂˣ := ⟨ψ r, ψ
    (-r), by rw [← ψ.map_add_eq_mul, add_neg_cancel, ψ.map_zero_eq_one], by rw [← ψ.map_add_eq_mul,
    neg_add_cancel, ψ.map_zero_eq_one]⟩
section HeisenbergGrp
variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] {ω : LinearMap.BilinForm
  R W}
/-- Heisenberg group structure `(w₁, t₁) * (w₂, t₂) = (w₁ + w₂, t₁ + t₂ + (1/2) ω(w₁, w₂))`. -/
scoped instance instGroupHeisenberg [Invertible (2 : R)] : Group (Heisenberg ω) where
  mul h₁ h₂ := ⟨h₁.vec + h₂.vec, h₁.central + h₂.central + ⅟(2 : R) * ω h₁.vec h₂.vec⟩
  one := ⟨0, 0⟩
  inv h := ⟨-h.vec, -h.central + ⅟(2 : R) * ω h.vec h.vec⟩
  mul_assoc h₁ h₂ h₃ := Heisenberg.ext (add_assoc h₁.vec h₂.vec h₃.vec) (by
    change (h₁.central + h₂.central + ⅟(2 : R) * ω h₁.vec h₂.vec) + h₃.central + ⅟(2 : R) * ω
      (h₁.vec + h₂.vec) h₃.vec = h₁.central + (h₂.central + h₃.central + ⅟(2 : R) * ω h₂.vec h₃.vec)
      + ⅟(2 : R) * ω h₁.vec (h₂.vec + h₃.vec)
    simp only [map_add, LinearMap.add_apply]
    ring)
  one_mul h := Heisenberg.ext (zero_add h.vec) (by
    change 0 + h.central + ⅟(2 : R) * ω 0 h.vec = h.central
    simp)
  mul_one h := Heisenberg.ext (add_zero h.vec) (by
    change h.central + 0 + ⅟(2 : R) * ω h.vec 0 = h.central
    simp)
  inv_mul_cancel h := Heisenberg.ext (neg_add_cancel h.vec) (by
    change -h.central + ⅟(2 : R) * ω h.vec h.vec + h.central + ⅟(2 : R) * ω (-h.vec) h.vec = 0
    simp only [map_neg, LinearMap.neg_apply, mul_neg]
    ring)
/-- Vector coordinate of `1 : Heisenberg ω`. -/
@[scoped simp] theorem heis_one_vec [Invertible (2 : R)] : (1 : Heisenberg ω).vec = 0 := rfl
/-- Central coordinate of `1 : Heisenberg ω`. -/
@[scoped simp] theorem heis_one_central [Invertible (2 : R)] : (1 : Heisenberg ω).central = 0 := rfl
/-- Vector coordinate of a Heisenberg product. -/
@[scoped simp] theorem heis_mul_vec [Invertible (2 : R)] (h₁ h₂ : Heisenberg ω) : (h₁ * h₂).vec =
    h₁.vec + h₂.vec := rfl
/-- Central coordinate of a Heisenberg product. -/
@[scoped simp] theorem heis_mul_central [Invertible (2 : R)] (h₁ h₂ : Heisenberg ω) : (h₁ *
    h₂).central = h₁.central + h₂.central + ⅟(2 : R) * ω h₁.vec h₂.vec := rfl
/-- Vector coordinate of a Heisenberg inverse. -/
@[scoped simp]
theorem heis_inv_vec [Invertible (2 : R)] (h : Heisenberg ω) : h⁻¹.vec = -h.vec := rfl
private theorem heis_inv_central_isAlt [Invertible (2 : R)] (hAlt : ω.IsAlt) (h : Heisenberg ω) :
    h⁻¹.central = -h.central := by
  change -h.central + ⅟(2 : R) * ω h.vec h.vec = -h.central
  rw [hAlt h.vec, mul_zero, add_zero]
/-- Heisenberg commutator identity `h₁ * h₂ * h₁⁻¹ * h₂⁻¹ = (0, ω(w₁, w₂))` for alternating `ω`. -/
theorem commutator_heisenberg [Invertible (2 : R)] (hAlt : ω.IsAlt) (h₁ h₂ : Heisenberg ω) : h₁ * h₂
    * h₁⁻¹ * h₂⁻¹ = ⟨0, ω h₁.vec h₂.vec⟩ := by
  ext
  · simp only [heis_mul_vec, heis_inv_vec]
    abel
  · simp only [heis_mul_central, heis_mul_vec, heis_inv_vec, heis_inv_central_isAlt hAlt, map_add,
      map_neg, LinearMap.add_apply, LinearMap.neg_apply, hAlt h₁.vec, hAlt h₂.vec]
    rw [← LinearMap.IsAlt.neg hAlt h₁.vec h₂.vec]
    trans (((2 : R) * ⅟(2 : R)) * ω h₁.vec h₂.vec)
    · ring
    · rw [mul_invOf_self, one_mul]
/-- Exact characterization of the center `Z(H(W)) = {(0, t)}` for alternating nondegenerate `ω`. -/
theorem mem_center_heisenberg_iff [Invertible (2 : R)] (hAlt : ω.IsAlt) (hSep : ∀ w₁ : W, (∀ w₂ : W,
    ω w₁ w₂ = 0) → w₁ = 0) (h : Heisenberg ω) : h ∈ Subgroup.center (Heisenberg ω) ↔ h.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hCen ↦ hSep h.vec fun w₂ ↦ ?_, fun hVec g ↦ Heisenberg.ext (by simp [hVec]) (by simp
    [hVec, add_comm])⟩
  have hComm : (⟨w₂, 0⟩ : Heisenberg ω) * h * (⟨w₂, 0⟩ : Heisenberg ω)⁻¹ * h⁻¹ = 1 := by
    simp [hCen ⟨w₂, 0⟩]
  rw [commutator_heisenberg hAlt, ← LinearMap.IsAlt.neg hAlt h.vec w₂] at hComm
  exact neg_eq_zero.mp (congrArg Heisenberg.central hComm)
/-- Central character homomorphism `Z(H(W)) →* ℂˣ` induced by `ψ` for alternating `ω`. -/
noncomputable def heisCenterChar [Invertible (2 : R)] (hAlt : ω.IsAlt) (hSep : ∀ w₁ : W, (∀ w₂ : W,
    ω w₁ w₂ = 0) → w₁ = 0) (ψ : AddChar R ℂ) : Subgroup.center (Heisenberg ω) →* ℂˣ where
  toFun z := addCharUnit ψ z.1.central
  map_one' := Units.ext ψ.map_zero_eq_one
  map_mul' z₁ z₂ := by
    have hz₁ : z₁.1.vec = 0 := (mem_center_heisenberg_iff hAlt hSep z₁.1).mp z₁.2
    ext
    dsimp [addCharUnit]
    simp [hz₁, ψ.map_add_eq_mul]
/-- Faithfulness of `heisCenterChar` when `ψ` is faithful. -/
theorem inj_heisCenterChar [Invertible (2 : R)] (hAlt : ω.IsAlt) (hSep : ∀ w₁ : W, (∀ w₂ : W, ω w₁
    w₂ = 0) → w₁ = 0) {ψ : AddChar R ℂ} (hFaith : IsFaithfulChar ψ) : Function.Injective
    (heisCenterChar hAlt hSep ψ) := fun z₁ z₂ hEq ↦
  Subtype.ext (Heisenberg.ext
    (((mem_center_heisenberg_iff hAlt hSep z₁.1).mp z₁.2).trans
      ((mem_center_heisenberg_iff hAlt hSep z₂.1).mp z₂.2).symm)
    (hFaith (congrArg Units.val hEq)))
end HeisenbergGrp
/-! ### Section 3: Self-dual lattices, Lagrangian splittings, and finite quotients -/
section SelfDualLat
variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
section SelfDualDefs
variable (ω : LinearMap.BilinForm R W) (ψ : AddChar R ℂ)
/-- Pontryagin-symplectic dual submodule `B^⊥ = {w ∈ W | ∀ b ∈ B, ψ(ω(w, b)) = 1}`. -/
def dualSubmodule (ω : LinearMap.BilinForm R W) (ψ : AddChar R ℂ) (B : Submodule R W) : Submodule R
    W :=
  ⟨⟨⟨{ w : W | ∀ b ∈ B, ψ (ω w b) = 1 }, fun hw₁ hw₂ b hb ↦ by
      rw [map_add, LinearMap.add_apply, ψ.map_add_eq_mul, hw₁ b hb, hw₂ b hb, mul_one]⟩,
    fun _ _ ↦ by simp⟩,
  fun r w hw b hb ↦ by
    rw [show ω (r • w) b = ω w (r • b) by simp [map_smul, smul_eq_mul]]
    exact hw (r • b) (B.smul_mem r hb)⟩
/-- Membership characterization for `dualSubmodule ω ψ B`. -/
@[scoped simp] theorem mem_dualSubmodule_iff (ω : LinearMap.BilinForm R W) (ψ : AddChar R ℂ) (B :
    Submodule R W) (w : W) : w ∈ dualSubmodule ω ψ B ↔ ∀ b ∈ B, ψ (ω w b) = 1 := Iff.rfl
/-- Isotropic lattice predicate `B ≤ B^⊥`, meaning `ω(B, B) ⊆ ker ψ`. -/
def IsIsotropicLat (B : Submodule R W) : Prop := B ≤ dualSubmodule ω ψ B
/-- Self-dual lattice predicate `B^⊥ = B`. -/
def IsSelfDual (B : Submodule R W) : Prop := dualSubmodule ω ψ B = B
end SelfDualDefs
/-- Every self-dual lattice is isotropic. -/
theorem isIsotropic_of_selfDual {ω : LinearMap.BilinForm R W} {ψ : AddChar R ℂ} {B : Submodule R W}
    (hSD : IsSelfDual ω ψ B) : IsIsotropicLat ω ψ B := le_of_eq hSD.symm
end SelfDualLat
/-- First Lagrangian polarization block `X × {0}` inside `X × Y`. -/
def lagrSubX (R : Type*) [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] : Submodule R (X × Y) := LinearMap.range (LinearMap.inl R X Y)
/-- Second Lagrangian polarization block `{0} × Y` inside `X × Y`. -/
def lagrSubY (R : Type*) [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] : Submodule R (X × Y) := LinearMap.range (LinearMap.inr R X Y)
section PolarizedLat
variable {R : Type*} [CommRing R] {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y]
/-- Direct-sum complementarity `(X × {0}) ⊕ ({0} × Y) = X × Y`. -/
theorem isCompl_lagrSub : IsCompl (lagrSubX R : Submodule R (X × Y)) (lagrSubY R) := by
  refine IsCompl.of_eq (le_antisymm ?_ bot_le) (top_le_iff.mp fun ⟨x, y⟩ _ ↦ ?_)
  · rintro ⟨x, y⟩ ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
    rw [Submodule.mem_bot]
    exact Prod.ext (congrArg Prod.fst hy).symm (congrArg Prod.snd hx).symm
  · rw [show (x, y) = (x, (0 : Y)) + ((0 : X), y) by simp]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩
/-- Polarization splitting predicate `B = (B ⊓ X) ⊔ (B ⊓ Y)` for a lattice in `X × Y`. -/
def IsPolarizedLat (B : Submodule R (X × Y)) : Prop := B = (B ⊓ lagrSubX R) ⊔ (B ⊓ lagrSubY R)
/-- Product submodule `BX.prod BY` always splits along `lagrSubX` and `lagrSubY`. -/
theorem isPolarizedLat_prod (BX : Submodule R X) (BY : Submodule R Y) : IsPolarizedLat (BX.prod BY)
    := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [show (x, y) = (x, (0 : Y)) + ((0 : X), y) by simp]
  exact Submodule.add_mem_sup ⟨⟨hx, BY.zero_mem⟩, ⟨x, rfl⟩⟩ ⟨⟨BX.zero_mem, hy⟩, ⟨y, rfl⟩⟩
/-- Self-duality of `{0} × Y` under a faithful character and left-separating pairing `β`. -/
theorem isSelfDual_lagrSubY (β : X →ₗ[R] Y →ₗ[R] R) (hSepX : ∀ x : X, (∀ y : Y, β x y = 0) → x = 0)
    {ψ : AddChar R ℂ} (hFaith : IsFaithfulChar ψ) : IsSelfDual (polarizedSympForm β) ψ (lagrSubY R)
    := by
  ext ⟨x, y⟩
  simp only [mem_dualSubmodule_iff, lagrSubY, LinearMap.mem_range, LinearMap.inr_apply,
    polarizedSympForm_apply]
  refine ⟨fun hOrth ↦ ?_, ?_⟩
  · have hx : x = 0 := hSepX x fun y' ↦ by
      have hEval := hOrth (0, y') ⟨y', rfl⟩
      simp only [map_zero, LinearMap.zero_apply, sub_zero] at hEval
      exact hFaith (hEval.trans ψ.map_zero_eq_one.symm)
    exact ⟨y, Prod.ext hx.symm rfl⟩
  · rintro ⟨_, hEq⟩ _ ⟨_, rfl⟩
    have hx : x = 0 := (congrArg Prod.fst hEq).symm
    rw [hx]
    simp
end PolarizedLat
/-- Scalar-multiple submodule `{r • y | y ∈ M}` inside an `R`-module `M`. -/
def scalarSubmodule {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (r : R) :
    Submodule R M :=
  ⟨⟨⟨{ v : M | ∃ y : M, r • y = v },
      fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ⟨y₁ + y₂, by rw [smul_add, hy₁, hy₂]⟩⟩,
    ⟨0, smul_zero r⟩⟩,
  fun c _ ⟨y, hy⟩ ↦ ⟨c • y, by rw [← hy, smul_comm]⟩⟩
/-- Principal uniformizer block `(q : ZMod (q^2)) • M` inside `Fin m × Fin r → ZMod (q^2)`. -/
def adicBlockLat (q m r : ℕ) : Submodule (ZMod (q ^ 2)) (Fin m × Fin r → ZMod (q ^ 2)) :=
    scalarSubmodule (Fin m × Fin r → ZMod (q ^ 2)) (q : ZMod (q ^ 2))
/-- Balanced self-dual adic lattice `B_v = q X ⊕ q Y` over `ZMod (q^2)`. -/
def adicBalancedLat (q m r : ℕ) : Submodule (ZMod (q ^ 2)) ((Fin m × Fin r → ZMod (q ^ 2)) × (Fin m
    × Fin r → ZMod (q ^ 2))) := (adicBlockLat q m r).prod (adicBlockLat q m r)
/-- Super-self-dual adic lattice `π_v⁻¹ B_v = X ⊕ Y` over `ZMod (q^2)`. -/
def adicSuperLat (q m r : ℕ) : Submodule (ZMod (q ^ 2)) ((Fin m × Fin r → ZMod (q ^ 2)) × (Fin m ×
    Fin r → ZMod (q ^ 2))) := ⊤
/-- Nonsingular adic Gram weights `1 + q * i` and `1 + q * (j + 1)` over `ZMod (q^2)`. -/
def adicUnitGram (q m r : ℕ) : TraceSympGram m r (ZMod (q ^ 2)) where
  hermWeight i := 1 + (q : ZMod (q ^ 2)) * (i.val : ZMod (q ^ 2))
  skewWeight j := 1 + (q : ZMod (q ^ 2)) * ((j.val + 1 : ℕ) : ZMod (q ^ 2))
private theorem stdChar_zero {N : ℕ} [NeZero N] {x : ZMod N} (h : ZMod.stdAddChar x = 1) : x = 0 :=
    ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm)
private theorem zmod_q_sq_zero (q : ℕ) : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
  norm_cast
  rw [← sq]
  exact ZMod.natCast_self (q ^ 2)
/-- Every diagonal entry `1 + q * c` of `adicUnitGram q m r` is a unit in `ZMod (q^2)`. -/
theorem isNonsing_adicUnitGram (q m r : ℕ) : IsNonsingGram (adicUnitGram q m r) := by
  have hU (c : ZMod (q ^ 2)) : IsUnit (1 + (q : ZMod (q ^ 2)) * c) := IsUnit.of_mul_eq_one (1 - (q :
    ZMod (q ^ 2)) * c) (by
      rw [show (1 + (q : ZMod (q ^ 2)) * c) * (1 - (q : ZMod (q ^ 2)) * c) = 1 - ((q : ZMod (q ^ 2))
        * (q : ZMod (q ^ 2))) * (c * c) by ring, zmod_q_sq_zero, zero_mul, sub_zero])
  exact ⟨fun _ ↦ hU _, fun _ ↦ hU _⟩
private theorem mem_zmod_q_iff {q : ℕ} (hq : 1 < q) (x : ZMod (q ^ 2)) : (∃ y : ZMod (q ^ 2), (q :
    ZMod (q ^ 2)) * y = x) ↔ q ∣ x.val := by
  have hNe2 : NeZero (q ^ 2) := ⟨Nat.ne_of_gt (pow_pos (Nat.lt_trans Nat.zero_lt_one hq) 2)⟩
  have hDvd : q ∣ q ^ 2 := ⟨q, sq q⟩
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨(c : ZMod (q ^ 2)), ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    exact (Nat.dvd_mod_iff hDvd).mpr (Nat.dvd_mul_right q y.val)
  · have hCast : ((q * c : ℕ) : ZMod (q ^ 2)) = x := by rw [← hc, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul] using hCast
private theorem zmod_q_ann_iff {q : ℕ} (hq : 1 < q) (x : ZMod (q ^ 2)) : (q : ZMod (q ^ 2)) * x = 0
    ↔ q ∣ x.val := by
  have hPosQ : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  have hNe2 : NeZero (q ^ 2) := ⟨Nat.ne_of_gt (pow_pos hPosQ 2)⟩
  refine ⟨fun hZero ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hCast : ((q * x.val : ℕ) : ZMod (q ^ 2)) = 0 := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hZero
    have hDvd : q * q ∣ q * x.val := sq q ▸ (ZMod.natCast_eq_zero_iff (q * x.val) (q ^ 2)).mp hCast
    exact (Nat.mul_dvd_mul_iff_left hPosQ).mp hDvd
  · have hCast : (x : ZMod (q ^ 2)) = ((q * c : ℕ) : ZMod (q ^ 2)) := by
      rw [← hc, ZMod.natCast_zmod_val]
    rw [hCast, Nat.cast_mul, ← mul_assoc, zmod_q_sq_zero, zero_mul]
private theorem mem_adicBlockLat_iff {q m r : ℕ} (hq : 1 < q) (x : Fin m × Fin r → ZMod (q ^ 2)) : x
    ∈ adicBlockLat q m r ↔ ∀ u : Fin m × Fin r, q ∣ (x u).val := by
  change (∃ y : Fin m × Fin r → ZMod (q ^ 2), (q : ZMod (q ^ 2)) • y = x) ↔ _
  refine ⟨?_, fun hAll ↦ ?_⟩
  · rintro ⟨y, rfl⟩ u
    exact (mem_zmod_q_iff hq ((q : ZMod (q ^ 2)) * y u)).mp ⟨y u, rfl⟩
  · choose y hy using fun u ↦ (mem_zmod_q_iff hq (x u)).mpr (hAll u)
    exact ⟨y, funext hy⟩
private theorem sum_adic_pair_zero {q m r : ℕ} (hq : 1 < q) (G : TraceSympGram m r (ZMod (q ^ 2)))
    {a b : Fin m × Fin r → ZMod (q ^ 2)} (ha : a ∈ adicBlockLat q m r) (hb : b ∈ adicBlockLat q m r)
    : (∑ u : Fin m × Fin r, G.hermWeight u.1 * G.skewWeight u.2 * a u * b u) = 0 := by
  rw [mem_adicBlockLat_iff hq] at ha hb
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases (mem_zmod_q_iff hq (b u)).mpr (hb u) with ⟨z, hz⟩
  rw [← hz, show G.hermWeight u.1 * G.skewWeight u.2 * a u * ((q : ZMod (q ^ 2)) * z) = G.hermWeight
    u.1 * G.skewWeight u.2 * ((q : ZMod (q ^ 2)) * a u) * z by ring, (zmod_q_ann_iff hq (a u)).mpr
    (ha u), mul_zero, zero_mul]
/-- Self-duality `B_v^⊥ = B_v` of `adicBalancedLat q m r` for any nonsingular `G` and `1 < q`. -/
theorem isSelfDual_adicBalanced (q m r : ℕ) [NeZero q] (hq : 1 < q) {G : TraceSympGram m r (ZMod (q
    ^ 2))} (hG : IsNonsingGram G) : IsSelfDual (traceSympForm G) ZMod.stdAddChar (adicBalancedLat q
    m r) := by
  classical
  have hUnit (u : Fin m × Fin r) : IsUnit (G.hermWeight u.1 * G.skewWeight u.2) := (hG.1 u.1).mul
    (hG.2 u.2)
  have hSingle (u : Fin m × Fin r) : (fun v : Fin m × Fin r ↦ if v = u then (q : ZMod (q ^ 2)) else
    0) ∈ adicBlockLat q m r := ⟨fun v ↦ if v = u then 1 else 0, funext fun _ ↦ by simp
    [Pi.smul_apply, smul_eq_mul]⟩
  ext ⟨x, y⟩
  rw [mem_dualSubmodule_iff]
  refine ⟨fun hOrth ↦ ⟨(mem_adicBlockLat_iff hq x).mpr fun u ↦ ?_,
    (mem_adicBlockLat_iff hq y).mpr fun u ↦ ?_⟩, fun ⟨hx, hy⟩ ⟨bx, by'⟩ ⟨hbx, hby⟩ ↦ ?_⟩
  · have hEval := hOrth (0, fun v ↦ if v = u then (q : ZMod (q ^ 2)) else 0) ⟨Submodule.zero_mem _,
      hSingle u⟩
    simp only [traceSympForm_apply, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      sub_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
    have h0 := stdChar_zero hEval
    rw [show G.hermWeight u.1 * G.skewWeight u.2 * x u * (q : ZMod (q ^ 2)) = G.hermWeight u.1 *
      G.skewWeight u.2 * ((q : ZMod (q ^ 2)) * x u) by ring] at h0
    exact (zmod_q_ann_iff hq (x u)).mp ((hUnit u).mul_right_eq_zero.mp h0)
  · have hEval := hOrth ((fun v ↦ if v = u then (q : ZMod (q ^ 2)) else 0), 0) ⟨hSingle u,
      Submodule.zero_mem _⟩
    simp only [traceSympForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub,
      mul_ite, zero_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
    have h0 := neg_eq_zero.mp (stdChar_zero hEval)
    rw [show G.hermWeight u.1 * G.skewWeight u.2 * (q : ZMod (q ^ 2)) * y u = G.hermWeight u.1 *
      G.skewWeight u.2 * ((q : ZMod (q ^ 2)) * y u) by ring] at h0
    exact (zmod_q_ann_iff hq (y u)).mp ((hUnit u).mul_right_eq_zero.mp h0)
  · rw [traceSympForm_apply, sum_adic_pair_zero hq G hx hby, sum_adic_pair_zero hq G hbx hy,
      sub_self, ZMod.stdAddChar.map_zero_eq_one]
/-- Polarization splitting `B_v = (B_v ⊓ X) ⊔ (B_v ⊓ Y)` for `adicBalancedLat q m r`. -/
theorem isPolarized_adicBalanced (q m r : ℕ) : IsPolarizedLat (adicBalancedLat q m r) :=
    isPolarizedLat_prod _ _
private theorem natCard_adicBlockLat (q m r : ℕ) (hq : 1 < q) : Nat.card (adicBlockLat q m r) = q ^
    (m * r) := by
  have hNe2 : NeZero (q ^ 2) := ⟨Nat.ne_of_gt (pow_pos (Nat.lt_trans Nat.zero_lt_one hq) 2)⟩
  let T := LinearMap.lsmul (ZMod (q ^ 2)) (Fin m × Fin r → ZMod (q ^ 2)) (q : ZMod (q ^ 2))
  have hKer : LinearMap.ker T = adicBlockLat q m r := SetLike.ext fun x ↦ (LinearMap.mem_ker.trans
    ⟨fun h u ↦ (zmod_q_ann_iff hq (x u)).mp (congrFun h u), fun h ↦ funext fun u ↦ (zmod_q_ann_iff
    hq (x u)).mpr (h u)⟩).trans (mem_adicBlockLat_iff hq x).symm
  have hLag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker
    T).toAddSubgroup
  change Nat.card (Fin m × Fin r → ZMod (q ^ 2)) = Nat.card (_ ⧸ LinearMap.ker T) * Nat.card
    (LinearMap.ker T) at hLag
  rw [Nat.card_congr T.quotKerEquivRange.toEquiv, show LinearMap.range T = adicBlockLat q m r from
    rfl, hKer] at hLag
  have hTop : Nat.card (Fin m × Fin r → ZMod (q ^ 2)) = q ^ (m * r) * q ^ (m * r) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      ZMod.card]
    rw [sq, mul_pow]
  exact Nat.mul_self_inj.mp (hLag.symm.trans hTop)
/-- Finite residue quotient `Q_B = B_v / π_v B_v` for `adicBalancedLat q m r` and `π_v = q`. -/
def adicLatQuot (q m r : ℕ) : Type := adicBalancedLat q m r ⧸ scalarSubmodule (adicBalancedLat q m
    r) (q : ZMod (q ^ 2))
/-- Finite Lagrangian quotient `(B_v ∩ X) / π_v (B_v ∩ X)` for `adicBlockLat q m r`. -/
def adicLagrQuot (q m r : ℕ) : Type := adicBlockLat q m r ⧸ scalarSubmodule (adicBlockLat q m r) (q
    : ZMod (q ^ 2))
/-- Explicit `Fintype` structure on `adicLatQuot q m r` when `[NeZero q]`. -/
noncomputable scoped instance instFintypeLat (q m r : ℕ) [NeZero q] : Fintype (adicLatQuot q m r)
    := by
  classical
  unfold adicLatQuot
  infer_instance
/-- Explicit `Fintype` structure on `adicLagrQuot q m r` when `[NeZero q]`. -/
noncomputable scoped instance instFintypeLagr (q m r : ℕ) [NeZero q] : Fintype (adicLagrQuot q m r)
    := by
  classical
  unfold adicLagrQuot
  infer_instance
private def prodSubEquiv {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (A : Submodule R X) (B : Submodule R Y) : A.prod B ≃ A × B := ⟨fun p ↦ (⟨p.1.1,
    p.2.1⟩, ⟨p.1.2, p.2.2⟩), fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private theorem q_smul_adicBlock_eq_zero {q m r : ℕ} (y : adicBlockLat q m r) : (q : ZMod (q ^ 2)) •
    y.1 = 0 := by
  rcases y.2 with ⟨z, hz⟩
  rw [← hz, smul_smul, zmod_q_sq_zero, zero_smul]
/-- Exact Lagrangian quotient cardinality `Nat.card (adicLagrQuot q m r) = q ^ (m * r)`. -/
theorem natCard_adicLagrQuot (q m r : ℕ) (hq : 1 < q) : Nat.card (adicLagrQuot q m r) = q ^ (m * r)
    := by
  have hBot : scalarSubmodule (adicBlockLat q m r) (q : ZMod (q ^ 2)) = ⊥ := eq_bot_iff.mpr fun v
    ⟨y, hy⟩ ↦ Subtype.ext (by
      rw [← congrArg Subtype.val hy]
      exact q_smul_adicBlock_eq_zero y)
  rw [adicLagrQuot, Nat.card_congr (Submodule.quotEquivOfEqBot _ hBot).toEquiv, natCard_adicBlockLat
    q m r hq]
/-- Exact finite quotient cardinality `Nat.card Q_B = q ^ (2 * m * r)` for `1 < q`. -/
theorem natCard_adicLatQuot (q m r : ℕ) (hq : 1 < q) : Nat.card (adicLatQuot q m r) = q ^ (2 * m *
    r) := by
  have hBot : scalarSubmodule (adicBalancedLat q m r) (q : ZMod (q ^ 2)) = ⊥ :=
    eq_bot_iff.mpr fun v ⟨y, hy⟩ ↦ Subtype.ext (Prod.ext
      (by rw [← congrArg (fun p ↦ p.1.1) hy]
          exact q_smul_adicBlock_eq_zero ⟨y.1.1, y.2.1⟩)
      (by rw [← congrArg (fun p ↦ p.1.2) hy]
          exact q_smul_adicBlock_eq_zero ⟨y.1.2, y.2.2⟩))
  rw [adicLatQuot, Nat.card_congr (Submodule.quotEquivOfEqBot _ hBot).toEquiv, adicBalancedLat,
    Nat.card_congr (prodSubEquiv _ _), Nat.card_prod, natCard_adicBlockLat q m r hq, ← pow_add, ←
    two_mul, Nat.mul_assoc]
/-- Strict positivity `0 < Nat.card Q_B` of the finite lattice quotient for `1 < q`. -/
theorem natCard_adicLatQuot_pos (q m r : ℕ) (hq : 1 < q) : 0 < Nat.card (adicLatQuot q m r) := by
  rw [natCard_adicLatQuot q m r hq]
  exact pow_pos (Nat.lt_trans Nat.zero_lt_one hq) (2 * m * r)
/-! ### Section 4: Rao-Kudla compact-induction lattice oscillator representation -/
section LatticeOscillator
variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
/-- Heisenberg lattice subgroup `H(B) = B × R` inside `Heisenberg ω`. -/
def heisLatSubgroup (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (B : Submodule R W) :
    Subgroup (Heisenberg ω) :=
  ⟨⟨⟨{ h : Heisenberg ω | h.vec ∈ B }, fun ha hb ↦ B.add_mem ha hb⟩, B.zero_mem⟩,
    fun ha ↦ B.neg_mem ha⟩
/-- Membership characterization for `heisLatSubgroup ω B`. -/
@[scoped simp] theorem mem_heisLatSubgroup_iff (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (B
    : Submodule R W) (h : Heisenberg ω) : h ∈ heisLatSubgroup ω B ↔ h.vec ∈ B := Iff.rfl
private theorem isot_half {ω : LinearMap.BilinForm R W} [Invertible (2 : R)] {ψ : AddChar R ℂ} {B :
    Submodule R W} (hI : IsIsotropicLat ω ψ B) {a b : W} (ha : a ∈ B) (hb : b ∈ B) : ψ (⅟(2 : R) * ω
    a b) = 1 := by
  rw [show ⅟(2 : R) * ω a b = ω ((⅟(2 : R)) • a) b by simp [map_smul, smul_eq_mul]]
  exact hI (B.smul_mem (⅟(2 : R)) ha) b hb
/-- Finite support modulo `B` in `W ⧸ B` for compactly induced functions. -/
def HasFinSupp (B : Submodule R W) (φ : W → ℂ) : Prop := Function.HasFiniteSupport fun q : W ⧸ B ↦ φ
    (Quotient.out q)
/-- Characteristic indicator function `1_B : W → ℂ` of a lattice `B`. -/
noncomputable def latVacuum (B : Submodule R W) : W → ℂ := fun w ↦ by classical exact if w ∈ B then
    1 else 0
/-- Evaluation of `latVacuum B` at `0`. -/
@[scoped simp] theorem latVacuum_zero (B : Submodule R W) : latVacuum B 0 = 1 := by
  simp [latVacuum, B.zero_mem]
/-- Sesquilinear `L^2`-inner product on `W → ℂ` modulo a lattice `B`. -/
noncomputable def latInner (B : Submodule R W) (φ₁ φ₂ : W → ℂ) : ℂ := ∑ᶠ q : W ⧸ B, star (φ₁
    (Quotient.out q)) * φ₂ (Quotient.out q)
/-- Squared `L^2`-norm `(latInner B φ φ).re` on lattice oscillator vectors. -/
noncomputable def latNormSq (B : Submodule R W) (φ : W → ℂ) : ℝ := (latInner B φ φ).re
/-- Unit normalization `latInner B (latVacuum B) (latVacuum B) = 1` of the lattice vacuum. -/
theorem latInner_vacuum_self (B : Submodule R W) : latInner B (latVacuum B) (latVacuum B) = 1 := by
  classical
  unfold latInner
  rw [finsum_eq_single _ (0 : W ⧸ B)]
  · simp [latVacuum, (Submodule.Quotient.mk_eq_zero B).mp (Submodule.Quotient.mk_out (0 : W ⧸ B))]
  · exact fun q hq ↦ by simp [latVacuum, show Quotient.out q ∉ B from fun m ↦ hq
      ((Submodule.Quotient.mk_out q).symm.trans ((Submodule.Quotient.mk_eq_zero B).mpr m))]
/-- Unit squared norm `latNormSq B (latVacuum B) = 1` of the lattice vacuum. -/
@[scoped simp]
theorem latNormSq_vacuum_self (B : Submodule R W) : latNormSq B (latVacuum B) = 1 := by
  simp [latNormSq, latInner_vacuum_self]
section OscCharDefs
variable (ω : LinearMap.BilinForm R W) (ψ : AddChar R ℂ)
/-- Multiplicativity of the extended central character `(b, t) ↦ ψ(t)` on `H(B)`. -/
def IsCharMul [Invertible (2 : R)] (B : Submodule R W) : Prop := ∀ h₁ ∈ heisLatSubgroup ω B, ∀ h₂ ∈
    heisLatSubgroup ω B, ψ (h₁ * h₂).central = ψ h₁.central * ψ h₂.central
/-- The naive character `(b, t) ↦ ψ(t)` on `H(B)` is multiplicative iff `B` is isotropic. -/
theorem isCharMul_iff_isotropic (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R ℂ)
    (B : Submodule R W) : IsCharMul ω ψ B ↔ IsIsotropicLat ω ψ B := by
  refine ⟨fun hMul b₁ hb₁ b₂ hb₂ ↦ ?_, fun hIsot h₁ hh₁ h₂ hh₂ ↦ by
    simp [heis_mul_central, ψ.map_add_eq_mul, isot_half hIsot hh₁ hh₂]⟩
  simpa [heis_mul_central, ψ.map_zero_eq_one, map_smul, smul_eq_mul, ← mul_assoc] using hMul ⟨(2 :
    R) • b₁, 0⟩ (B.smul_mem (2 : R) hb₁) ⟨b₂, 0⟩ hb₂
/-- Character homomorphism `H(B) →* ℂˣ` extending `ψ` when `B` is isotropic. -/
noncomputable def heisLatChar (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R ℂ)
    {B : Submodule R W} (hIsot : IsIsotropicLat ω ψ B) : heisLatSubgroup ω B →* ℂˣ where
  toFun h := addCharUnit ψ h.1.central
  map_one' := Units.ext ψ.map_zero_eq_one
  map_mul' h₁ h₂ := Units.ext ((isCharMul_iff_isotropic ω ψ B).mpr hIsot h₁.1 h₁.2 h₂.1 h₂.2)
/-- Lattice translation covariance `φ(w + b) = ψ((1/2) ω(w, b)) φ(w)` for `b ∈ B`. -/
def IsLatCovariant [Invertible (2 : R)] (B : Submodule R W) (φ : W → ℂ) : Prop := ∀ w : W, ∀ b ∈ B,
    φ (w + b) = ψ (⅟(2 : R) * ω w b) * φ w
/-- Compactly induced Rao-Kudla lattice oscillator submodule inside `W → ℂ`. -/
def latOscSubmodule [Invertible (2 : R)] (B : Submodule R W) : Submodule ℂ (W → ℂ) :=
  ⟨⟨⟨{ φ : W → ℂ | IsLatCovariant ω ψ B φ ∧ HasFinSupp B φ },
      fun h₁ h₂ ↦ ⟨fun w b hb ↦ by simp only [Pi.add_apply, h₁.1 w b hb, h₂.1 w b hb, mul_add],
        (h₁.2.union h₂.2).subset fun q hq ↦ by
          simp only [Function.mem_support, Pi.add_apply] at hq
          by_contra hNot
          simp only [Set.mem_union, Function.mem_support, not_or, Classical.not_not] at hNot
          exact hq (by rw [hNot.1, hNot.2, add_zero])⟩⟩,
    ⟨fun _ _ _ ↦ by simp, by simp [HasFinSupp, Function.HasFiniteSupport]⟩⟩,
  fun c φ hφ ↦ ⟨fun w b hb ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hφ.1 w b hb]
      ring,
    hφ.2.subset fun q hq ↦ by
      simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hq ⊢
      exact right_ne_zero_of_mul hq⟩⟩
/-- Heisenberg oscillator action `(ω_ψ(w₀, t₀) φ)(w) = ψ(t₀ + (1/2) ω(w, w₀)) φ(w + w₀)`. -/
def oscAct [Invertible (2 : R)] (h : Heisenberg ω) (φ : W → ℂ) : W → ℂ := fun w ↦ ψ (h.central + ⅟(2
    : R) * ω w h.vec) * φ (w + h.vec)
/-- Pointwise evaluation of `oscAct`. -/
@[scoped simp] theorem oscAct_apply [Invertible (2 : R)] (h : Heisenberg ω) (φ : W → ℂ) (w : W) :
    oscAct ω ψ h φ w = ψ (h.central + ⅟(2 : R) * ω w h.vec) * φ (w + h.vec) := rfl
/-- Identity law `oscAct ω ψ 1 φ = φ`. -/
@[scoped simp] theorem oscAct_one [Invertible (2 : R)] (φ : W → ℂ) : oscAct ω ψ 1 φ = φ := funext
    fun _ ↦ by simp
/-- Group homomorphism law `oscAct ω ψ (h₁ * h₂) φ = oscAct ω ψ h₁ (oscAct ω ψ h₂ φ)`. -/
theorem oscAct_mul [Invertible (2 : R)] (h₁ h₂ : Heisenberg ω) (φ : W → ℂ) : oscAct ω ψ (h₁ * h₂) φ
    = oscAct ω ψ h₁ (oscAct ω ψ h₂ φ) := funext fun w ↦ by
  simp only [oscAct_apply, heis_mul_central, heis_mul_vec, map_add, LinearMap.add_apply]
  rw [show h₁.central + h₂.central + ⅟(2 : R) * ω h₁.vec h₂.vec + ⅟(2 : R) * (ω w h₁.vec + ω w
    h₂.vec) = (h₁.central + ⅟(2 : R) * ω w h₁.vec) + (h₂.central + ⅟(2 : R) * (ω w h₂.vec + ω h₁.vec
    h₂.vec)) by ring, ψ.map_add_eq_mul, add_assoc, mul_assoc]
/-- Central character law `oscAct ω ψ ⟨0, t⟩ φ = ψ(t) • φ`. -/
theorem oscAct_central [Invertible (2 : R)] (t : R) (φ : W → ℂ) : oscAct ω ψ ⟨0, t⟩ φ = ψ t • φ :=
    funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
/-- `latVacuum B` belongs to `latOscSubmodule ω ψ B` if and only if `B` is isotropic. -/
theorem latVacuum_mem_iff [Invertible (2 : R)] (B : Submodule R W) : latVacuum B ∈ latOscSubmodule ω
    ψ B ↔ IsIsotropicLat ω ψ B := by
  classical
  refine ⟨fun hMem b₁ hb₁ b₂ hb₂ ↦ ?_, fun hIsot ↦ ⟨fun w b hb ↦ ?_, (Set.finite_singleton (0 : W ⧸
    B)).subset fun q hq ↦ ?_⟩⟩
  · have hEq := hMem.1 ((2 : R) • b₁) b₂ hb₂
    simp only [latVacuum, B.add_mem (B.smul_mem (2 : R) hb₁) hb₂, B.smul_mem (2 : R) hb₁,
      ↓reduceIte, mul_one, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, invOf_mul_self,
      one_mul] at hEq
    exact hEq.symm
  · by_cases hw : w ∈ B
    · simp [latVacuum, hw, B.add_mem hw hb, isot_half hIsot hw hb]
    · simp [latVacuum, hw, show w + b ∉ B from fun m ↦ hw (by simpa using B.sub_mem m hb)]
  · simp only [Function.mem_support, latVacuum, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Classical.not_not] at hq
    exact Set.mem_singleton_iff.mpr ((Submodule.Quotient.mk_out q).symm.trans
      ((Submodule.Quotient.mk_eq_zero B).mpr hq))
/-- Submodule of `B`-invariant vectors inside `latOscSubmodule ω ψ B`. -/
def latFixedSubmodule [Invertible (2 : R)] (B : Submodule R W) : Submodule ℂ (latOscSubmodule ω ψ B)
    :=
  ⟨⟨⟨{ φ | ∀ b ∈ B, oscAct ω ψ ⟨b, 0⟩ φ.1 = φ.1 },
      fun {φ₁ φ₂} h₁ h₂ b hb ↦ funext fun w ↦ by
        simpa [oscAct_apply, mul_add] using
          congr_arg₂ (· + ·) (congrFun (h₁ b hb) w) (congrFun (h₂ b hb) w)⟩,
    fun _ _ ↦ funext fun _ ↦ by simp [oscAct_apply]⟩,
  fun c φ hφ b hb ↦ funext fun w ↦ by
    simpa [oscAct_apply, mul_assoc, mul_left_comm] using congrArg (c * ·) (congrFun (hφ b hb) w)⟩
end OscCharDefs
section OscActThms
variable {ω : LinearMap.BilinForm R W}
private theorem covar_eq_zero_iff_out [Invertible (2 : R)] {ψ : AddChar R ℂ} {B : Submodule R W} {φ
    : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) {w : W} {q : W ⧸ B} (hq : Submodule.Quotient.mk w = q)
    : φ w = 0 ↔ φ (Quotient.out q) = 0 := by
  have hVal := hCov (Quotient.out q) (-Quotient.out q + w) ((Submodule.Quotient.eq' B).mp
    ((Submodule.Quotient.mk_out q).trans hq.symm))
  rw [add_neg_cancel_left] at hVal
  exact hVal ▸ (mul_eq_zero.trans (or_iff_right (addChar_ne_zero ψ _)))
/-- Preservation of `IsLatCovariant` under `oscAct` for alternating `ω`. -/
theorem isLatCovariant_oscAct [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B : Submodule
    R W} (h : Heisenberg ω) {φ : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) : IsLatCovariant ω ψ B
    (oscAct ω ψ h φ) := fun w b hb ↦ by
  simp only [oscAct_apply]
  rw [show w + b + h.vec = w + h.vec + b by abel, hCov (w + h.vec) b hb, ← mul_assoc, ←
    ψ.map_add_eq_mul]
  have hPhase : h.central + ⅟(2 : R) * ω (w + b) h.vec + ⅟(2 : R) * ω (w + h.vec) b = ⅟(2 : R) * ω w
    b + (h.central + ⅟(2 : R) * ω w h.vec) := by
    simp only [map_add, LinearMap.add_apply, ← LinearMap.IsAlt.neg hAlt h.vec b]
    ring
  rw [hPhase, ψ.map_add_eq_mul, mul_assoc]
/-- Preservation of `latOscSubmodule` under `oscAct` for alternating `ω`. -/
theorem oscAct_mem_latOsc [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B : Submodule R
    W} (h : Heisenberg ω) {φ : W → ℂ} (hMem : φ ∈ latOscSubmodule ω ψ B) : oscAct ω ψ h φ ∈
    latOscSubmodule ω ψ B := by
  refine ⟨isLatCovariant_oscAct hAlt h hMem.1, ?_⟩
  let sh : W ⧸ B ≃ W ⧸ B := Equiv.addRight (Submodule.Quotient.mk h.vec)
  refine (hMem.2.preimage sh.injective.injOn).subset fun q hq ↦ ?_
  simp only [Function.mem_support, oscAct_apply, mul_ne_zero_iff] at hq
  change φ (Quotient.out (q + Submodule.Quotient.mk h.vec)) ≠ 0
  have hMk : (Submodule.Quotient.mk (Quotient.out q + h.vec) : W ⧸ B) =
      q + Submodule.Quotient.mk h.vec := by
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out]
  exact mt (covar_eq_zero_iff_out hMem.1 hMk).mpr hq.2
/-- Group homomorphism `H(W) →* End_ℂ(latOscSubmodule ω ψ B)` of the lattice representation. -/
noncomputable def oscRepHom [Invertible (2 : R)] (hAlt : ω.IsAlt) (ψ : AddChar R ℂ) (B : Submodule R
    W) : Heisenberg ω →* Module.End ℂ (latOscSubmodule ω ψ B) where
  toFun h := ⟨⟨fun φ ↦ ⟨oscAct ω ψ h φ.1, oscAct_mem_latOsc hAlt h φ.2⟩,
    fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [oscAct_apply, mul_add])⟩,
    fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [oscAct_apply, mul_left_comm])⟩
  map_one' := LinearMap.ext fun φ ↦ Subtype.ext (oscAct_one ω ψ φ.1)
  map_mul' h₁ h₂ := LinearMap.ext fun φ ↦ Subtype.ext (oscAct_mul ω ψ h₁ h₂ φ.1)
/-- Action of `h ∈ H(B)` on `latVacuum B` scales by `ψ(h.central)` when `B` is isotropic. -/
theorem oscAct_latVacuum_of_mem [Invertible (2 : R)] {ψ : AddChar R ℂ} {B : Submodule R W} (hIsot :
    IsIsotropicLat ω ψ B) {h : Heisenberg ω} (hh : h ∈ heisLatSubgroup ω B) : oscAct ω ψ h
    (latVacuum B) = ψ h.central • latVacuum B := by
  classical
  ext w
  by_cases hw : w ∈ B
  · simp [oscAct_apply, latVacuum, hw, B.add_mem hw hh, ψ.map_add_eq_mul, isot_half hIsot hw hh]
  · simp [oscAct_apply, latVacuum, hw,
      show w + h.vec ∉ B from fun m ↦ hw (by simpa using B.sub_mem m hh)]
/-- Uniqueness of the `H(B)`-fixed line: any `B`-invariant vector equals `φ(0) • 1_B`. -/
theorem eq_eval_zero_smul_vacuum [Invertible (2 : R)] {ψ : AddChar R ℂ} {B : Submodule R W} (hSD :
    IsSelfDual ω ψ B) {φ : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) (hFix : ∀ b ∈ B, oscAct ω ψ ⟨b, 0⟩
    φ = φ) : φ = φ 0 • latVacuum B := by
  classical
  ext w
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hw : w ∈ B
  · simpa [latVacuum, hw] using hCov 0 w hw
  · have hwNot : ¬ ∀ b ∈ B, ψ (ω w b) = 1 := fun hD ↦ hw (hSD ▸ hD)
    simp only [not_forall] at hwNot
    rcases hwNot with ⟨b, hb, hNeOne⟩
    have hEqW := congrFun (hFix b hb) w
    simp only [oscAct_apply, zero_add, hCov w b hb, ← mul_assoc, ← ψ.map_add_eq_mul] at hEqW
    rw [show ⅟(2 : R) * ω w b + ⅟(2 : R) * ω w b = ((2 : R) * ⅟(2 : R)) * ω w b by ring,
      mul_invOf_self, one_mul] at hEqW
    have hSub0 : (ψ (ω w b) - 1) * φ w = 0 := by rw [sub_mul, one_mul, hEqW, sub_self]
    simp [latVacuum, hw, (mul_eq_zero.mp hSub0).resolve_left (sub_ne_zero.mpr hNeOne)]
/-- Evaluation at `0` gives a `ℂ`-linear isomorphism from `latFixedSubmodule ω ψ B` onto `ℂ`. -/
noncomputable def latFixedEquiv {ω : LinearMap.BilinForm R W} [Invertible (2 : R)] {ψ : AddChar R ℂ}
    {B : Submodule R W} (hSD : IsSelfDual ω ψ B) : latFixedSubmodule ω ψ B ≃ₗ[ℂ] ℂ where
  toFun φ := φ.1.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨⟨c • latVacuum B, (latOscSubmodule ω ψ B).smul_mem c
      ((latVacuum_mem_iff ω ψ B).mpr (isIsotropic_of_selfDual hSD))⟩,
    fun b hb ↦ funext fun w ↦ by
      simpa [oscAct_apply, mul_assoc, mul_left_comm] using congrArg (c * ·) (congrFun
        (oscAct_latVacuum_of_mem (isIsotropic_of_selfDual hSD) (h := ⟨b, 0⟩) hb) w)⟩
  left_inv φ := Subtype.ext (Subtype.ext (eq_eval_zero_smul_vacuum hSD φ.1.2.1 φ.2).symm)
  right_inv c := by simp [Pi.smul_apply, latVacuum_zero]
private theorem star_mul_eq_of_mk [Invertible (2 : R)] {ψ : AddChar R ℂ} (hψ : IsUnitaryChar ψ) {B :
    Submodule R W} {φ₁ φ₂ : W → ℂ} (h₁ : IsLatCovariant ω ψ B φ₁) (h₂ : IsLatCovariant ω ψ B φ₂) {w
    : W} {q : W ⧸ B} (hq : Submodule.Quotient.mk w = q) : star (φ₁ w) * φ₂ w = star (φ₁
    (Quotient.out q)) * φ₂ (Quotient.out q) := by
  have hb : -Quotient.out q + w ∈ B := (Submodule.Quotient.eq' B).mp ((Submodule.Quotient.mk_out
    q).trans hq.symm)
  have e₁ := h₁ (Quotient.out q) (-Quotient.out q + w) hb
  have e₂ := h₂ (Quotient.out q) (-Quotient.out q + w) hb
  rw [add_neg_cancel_left] at e₁ e₂
  rw [e₁, e₂, star_mul', mul_mul_mul_comm, hψ _, one_mul]
/-- Unitary `L^2`-inner-product preservation (isometry) of the Heisenberg action `oscAct`. -/
theorem latInner_oscAct [Invertible (2 : R)] {ψ : AddChar R ℂ} (hψ : IsUnitaryChar ψ) {B : Submodule
    R W} (h : Heisenberg ω) {φ₁ φ₂ : W → ℂ} (h₁ : IsLatCovariant ω ψ B φ₁) (h₂ : IsLatCovariant ω ψ
    B φ₂) : latInner B (oscAct ω ψ h φ₁) (oscAct ω ψ h φ₂) = latInner B φ₁ φ₂ := by
  unfold latInner
  let sh : W ⧸ B ≃ W ⧸ B := Equiv.addRight (Submodule.Quotient.mk h.vec)
  refine (finsum_congr fun q ↦ ?_).trans (finsum_comp_equiv sh (f := fun q ↦ star (φ₁ (Quotient.out
    q)) * φ₂ (Quotient.out q)))
  simp only [oscAct_apply, star_mul']
  rw [mul_mul_mul_comm, hψ _, one_mul]
  exact star_mul_eq_of_mk hψ h₁ h₂ (by
    dsimp [sh]
    rw [Submodule.Quotient.mk_out])
/-- Norm-squared isometry `latNormSq B (oscAct ω ψ h φ) = latNormSq B φ`. -/
theorem latNormSq_oscAct [Invertible (2 : R)] {ψ : AddChar R ℂ} (hψ : IsUnitaryChar ψ) {B :
    Submodule R W} (h : Heisenberg ω) {φ : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) : latNormSq B
    (oscAct ω ψ h φ) = latNormSq B φ := by simp [latNormSq, latInner_oscAct hψ h hCov hCov]
end OscActThms
/-! ### Section 5: Inter-lattice intertwiners, Schrodinger realization, cocycle, and stabilizer -/
private theorem finSubQuot [Finite W] (A C : Submodule R W) : Finite (C ⧸ A.comap C.subtype) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
/-- Rao volume normalization factor `q_v ^ (-d / 2)` on `ℝ`. -/
noncomputable def raoVolFactor (q d : ℕ) : ℝ := (q : ℝ) ^ (-(d : ℝ) / 2)
/-- Strict positivity `0 < raoVolFactor q d` under the residue guard `1 < q`. -/
theorem raoVolFactor_pos {q : ℕ} (hq : 1 < q) (d : ℕ) : 0 < raoVolFactor q d := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one hq)) _
/-- Exact cancellation `(raoVolFactor q d)^2 * q^d = 1` under the guard `1 < q`. -/
theorem raoVolFactor_sq_mul_pow {q : ℕ} (hq : 1 < q) (d : ℕ) : raoVolFactor q d ^ 2 * (q : ℝ) ^ d =
    1 := by
  have hqReal : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one hq)
  unfold raoVolFactor
  rw [sq, ← Real.rpow_add hqReal, ← Real.rpow_natCast (q : ℝ) d, ← Real.rpow_add hqReal, show -(d :
    ℝ) / 2 + -(d : ℝ) / 2 + (d : ℝ) = 0 by ring, Real.rpow_zero]
section IntertwinerDefs
variable (ω : LinearMap.BilinForm R W) (ψ : AddChar R ℂ)
/-- Unnormalized lattice averaging operator summing over `B₂ ⧸ B₁.comap B₂.subtype`. -/
noncomputable def latIntertwinerRaw (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar
    R ℂ) (B₁ B₂ : Submodule R W) (φ : W → ℂ) : W → ℂ := fun w ↦ ∑ᶠ c : B₂ ⧸ B₁.comap B₂.subtype, ψ
    (⅟(2 : R) * ω (Quotient.out c).1 w) * φ (w + (Quotient.out c).1)
/-- Normalized Rao lattice intertwining operator `q_v^(-d/2) * latIntertwinerRaw`. -/
noncomputable def latIntertwiner (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R
    ℂ) (q d : ℕ) (B₁ B₂ : Submodule R W) (φ : W → ℂ) : W → ℂ := (raoVolFactor q d : ℂ) •
    latIntertwinerRaw ω ψ B₁ B₂ φ
/-- Exact `H(W)`-equivariance of `latIntertwinerRaw`. -/
theorem latIntertwinerRaw_oscAct (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R
    ℂ) (B₁ B₂ : Submodule R W) [Finite (B₂ ⧸ B₁.comap B₂.subtype)] (h : Heisenberg ω) (φ : W → ℂ) :
    latIntertwinerRaw ω ψ B₁ B₂ (oscAct ω ψ h φ) = oscAct ω ψ h (latIntertwinerRaw ω ψ B₁ B₂ φ)
    := by
  cases nonempty_fintype (B₂ ⧸ B₁.comap B₂.subtype)
  ext w
  unfold latIntertwinerRaw
  simp only [oscAct_apply, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show w + (Quotient.out c).1 + h.vec = w + h.vec + (Quotient.out c).1 by abel]
  simp only [map_add, LinearMap.add_apply, ← mul_assoc, ← ψ.map_add_eq_mul]
  congr 2
  ring
/-- Exact `H(W)`-equivariance of the normalized Rao intertwiner `latIntertwiner`. -/
theorem latIntertwiner_oscAct (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R ℂ)
    (q d : ℕ) (B₁ B₂ : Submodule R W) [Finite (B₂ ⧸ B₁.comap B₂.subtype)] (h : Heisenberg ω) (φ : W
    → ℂ) : latIntertwiner ω ψ q d B₁ B₂ (oscAct ω ψ h φ) = oscAct ω ψ h (latIntertwiner ω ψ q d B₁
    B₂ φ) := funext fun _ ↦ by
  simp only [latIntertwiner, Pi.smul_apply, smul_eq_mul, latIntertwinerRaw_oscAct, oscAct_apply]
  ring
/-- Rao-Maslov triple cocycle scalar `c(B₁, B₂, B₃) ∈ ℂ` attached to three self-dual lattices. -/
noncomputable def raoTripleCocycle (ω : LinearMap.BilinForm R W) [Invertible (2 : R)] (ψ : AddChar R
    ℂ) (q d₁₂ d₂₃ d₁₃ : ℕ) (B₁ B₂ B₃ : Submodule R W) : ℂ := latIntertwiner ω ψ q d₁₃ B₃ B₁
    (latIntertwiner ω ψ q d₂₃ B₂ B₃ (latIntertwiner ω ψ q d₁₂ B₁ B₂ (latVacuum B₁))) 0
end IntertwinerDefs
private theorem char_orthog_sum {G : Type*} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) : (∑ g :
    G, χ g) = if ∀ g : G, χ g = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with hTriv
  · simp [hTriv]
  · simp only [not_forall] at hTriv
    rcases hTriv with ⟨g₀, hg₀⟩
    have hShift : χ g₀ * ∑ g : G, χ g = ∑ g : G, χ g := by
      rw [Finset.mul_sum]
      simp_rw [← χ.map_add_eq_mul]
      exact Equiv.sum_comp (Equiv.addLeft g₀) χ
    have hSub : (χ g₀ - 1) * ∑ g : G, χ g = 0 := by rw [sub_mul, one_mul, hShift, sub_self]
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hg₀)
private theorem card_eq_card_quot_comap_mul_inf (B₁ B₂ : Submodule R W) : Nat.card B₂ = Nat.card (B₂
    ⧸ B₁.comap B₂.subtype) * Nat.card (B₁ ⊓ B₂ : Submodule R W) := by
  have eInf : (B₁.comap B₂.subtype : Submodule R B₂) ≃ (B₁ ⊓ B₂ : Submodule R W) := ⟨fun x ↦ ⟨x.1.1,
    ⟨x.2, x.1.2⟩⟩, fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hLag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (B₁.comap
    B₂.subtype).toAddSubgroup
  change Nat.card B₂ = Nat.card (B₂ ⧸ B₁.comap B₂.subtype) * Nat.card (B₁.comap B₂.subtype) at hLag
  rwa [Nat.card_congr eInf] at hLag
private theorem latInner_smul_both [Finite W] (B : Submodule R W) (c : ℂ) (f₁ f₂ : W → ℂ) : latInner
    B (c • f₁) (c • f₂) = (star c * c) * latInner B f₁ f₂ := by
  have hFQ : Finite (W ⧸ B) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  cases nonempty_fintype (W ⧸ B)
  unfold latInner
  simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem raoVol_sq_cast {q : ℕ} (hq : 1 < q) (d : ℕ) : (raoVolFactor q d : ℂ) * (raoVolFactor
    q d : ℂ) * ((q ^ d : ℕ) : ℂ) = 1 := by
  norm_cast
  rw [← sq]
  exact_mod_cast raoVolFactor_sq_mul_pow hq d
section IntertwinerCovar
variable {ω : LinearMap.BilinForm R W}
private theorem latIntertwiner_term_eq [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B₁
    B₂ : Submodule R W} (hIsot₂ : IsIsotropicLat ω ψ B₂) {φ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁
    φ) (w : W) (b₂ : B₂) {c : B₂ ⧸ B₁.comap B₂.subtype} (hc : Submodule.Quotient.mk b₂ = c) : ψ (⅟(2
    : R) * ω b₂.1 w) * φ (w + b₂.1) = ψ (⅟(2 : R) * ω (Quotient.out c).1 w) * φ (w + (Quotient.out
    c).1) := by
  set u : W := -(Quotient.out c).1 + b₂.1
  have hu₁ : u ∈ B₁ := (Submodule.Quotient.eq' (B₁.comap B₂.subtype)).mp ((Submodule.Quotient.mk_out
    c).trans hc.symm)
  have hAddB : (Quotient.out c).1 + u = b₂.1 := add_neg_cancel_left _ _
  rw [show w + b₂.1 = w + (Quotient.out c).1 + u by rw [← hAddB, add_assoc],
    hCov₁ (w + (Quotient.out c).1) u hu₁, ← hAddB, ← mul_assoc, ← ψ.map_add_eq_mul]
  have hPhase : ⅟(2 : R) * ω ((Quotient.out c).1 + u) w + ⅟(2 : R) * ω (w + (Quotient.out c).1) u =
    ⅟(2 : R) * ω (Quotient.out c).1 w + ⅟(2 : R) * ω (Quotient.out c).1 u := by
    simp only [map_add, LinearMap.add_apply, ← LinearMap.IsAlt.neg hAlt w u]
    ring
  rw [hPhase, ψ.map_add_eq_mul, isot_half hIsot₂ (Quotient.out c).2 (B₂.add_mem (B₂.neg_mem
    (Quotient.out c).2) b₂.2), mul_one]
/-- `latIntertwinerRaw` maps `B₁`-covariant functions to `B₂`-covariant functions. -/
theorem isLatCovar_intertwinerRaw [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B₁ B₂ :
    Submodule R W} [Finite (B₂ ⧸ B₁.comap B₂.subtype)] (hIsot₂ : IsIsotropicLat ω ψ B₂) {φ : W → ℂ}
    (hCov₁ : IsLatCovariant ω ψ B₁ φ) : IsLatCovariant ω ψ B₂ (latIntertwinerRaw ω ψ B₁ B₂ φ) := by
  cases nonempty_fintype (B₂ ⧸ B₁.comap B₂.subtype)
  intro w b₂ hb₂
  unfold latIntertwinerRaw
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  let bSub : B₂ := ⟨b₂, hb₂⟩
  let eL : (B₂ ⧸ B₁.comap B₂.subtype) ≃ (B₂ ⧸ B₁.comap B₂.subtype) := ⟨(Submodule.Quotient.mk
    (-bSub) + ·), (-Submodule.Quotient.mk (-bSub) + ·), neg_add_cancel_left _, add_neg_cancel_left
    _⟩
  rw [← Equiv.sum_comp eL]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [eL, Equiv.coe_fn_mk]
  rw [← latIntertwiner_term_eq hAlt hIsot₂ hCov₁ (w + b₂) (-bSub + Quotient.out c)
    (by rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out])]
  have hShift : w + b₂ + (-bSub + Quotient.out c).1 = w + (Quotient.out c).1 := by
    change w + b₂ + (-b₂ + (Quotient.out c).1) = w + (Quotient.out c).1
    abel
  rw [hShift]
  have hIso : ψ (⅟(2 : R) * ω (Quotient.out c).1 b₂) = 1 := isot_half hIsot₂ (Quotient.out c).2 hb₂
  have hPhase : ⅟(2 : R) * ω (-b₂ + (Quotient.out c).1) (w + b₂) = ⅟(2 : R) * ω w b₂ + ⅟(2 : R) * ω
    (Quotient.out c).1 w + ⅟(2 : R) * ω (Quotient.out c).1 b₂ := by
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hAlt b₂, ←
      LinearMap.IsAlt.neg hAlt w b₂]
    ring
  change ψ (⅟(2 : R) * ω (-b₂ + (Quotient.out c).1) (w + b₂)) * φ (w + (Quotient.out c).1) = ψ (⅟(2
    : R) * ω w b₂) * (ψ (⅟(2 : R) * ω (Quotient.out c).1 w) * φ (w + (Quotient.out c).1))
  rw [hPhase, ψ.map_add_eq_mul, ψ.map_add_eq_mul, hIso, mul_one, mul_assoc]
private theorem isLatCovar_intertwiner [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {q d
    : ℕ} {B₁ B₂ : Submodule R W} [Finite (B₂ ⧸ B₁.comap B₂.subtype)] (hIsot₂ : IsIsotropicLat ω ψ
    B₂) {φ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁ φ) : IsLatCovariant ω ψ B₂ (latIntertwiner ω ψ q
    d B₁ B₂ φ) := fun w b hb ↦ by
  simp only [latIntertwiner, Pi.smul_apply, smul_eq_mul, isLatCovar_intertwinerRaw hAlt hIsot₂ hCov₁
    w b hb]
  ring
/-- Double-intertwiner identity `I^raw_{B₂, B₁} (I^raw_{B₁, B₂} φ) = [B₁ : B₁ ∩ B₂] • φ`. -/
theorem intertwinerRaw_comp_self [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B₁ B₂ :
    Submodule R W} [Finite (B₂ ⧸ B₁.comap B₂.subtype)] [Finite (B₁ ⧸ B₂.comap B₁.subtype)] (hSD₁ :
    IsSelfDual ω ψ B₁) (hIsot₂ : IsIsotropicLat ω ψ B₂) {φ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁
    φ) : latIntertwinerRaw ω ψ B₂ B₁ (latIntertwinerRaw ω ψ B₁ B₂ φ) = (Nat.card (B₁ ⧸ B₂.comap
    B₁.subtype) : ℂ) • φ := by
  classical
  cases nonempty_fintype (B₂ ⧸ B₁.comap B₂.subtype)
  cases nonempty_fintype (B₁ ⧸ B₂.comap B₁.subtype)
  ext w
  unfold latIntertwinerRaw
  simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun c₂ _ ↦ by
    trans ((ψ (⅟(2 : R) * ω (Quotient.out c₂).1 w) * φ (w + (Quotient.out c₂).1)) * ∑ c₁ : B₁ ⧸
      B₂.comap B₁.subtype, ψ (ω (Quotient.out c₂).1 (Quotient.out c₁).1))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [show w + (Quotient.out c₁).1 + (Quotient.out c₂).1 = w + (Quotient.out c₂).1 +
        (Quotient.out c₁).1 by abel, hCov₁ (w + (Quotient.out c₂).1) (Quotient.out c₁).1
        (Quotient.out c₁).2, ← mul_assoc, ← mul_assoc, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      have hPhase : ⅟(2 : R) * ω (Quotient.out c₁).1 w + ⅟(2 : R) * ω (Quotient.out c₂).1 (w +
        (Quotient.out c₁).1) + ⅟(2 : R) * ω (w + (Quotient.out c₂).1) (Quotient.out c₁).1 = ⅟(2 : R)
        * ω (Quotient.out c₂).1 w + ω (Quotient.out c₂).1 (Quotient.out c₁).1 := by
        simp only [map_add, LinearMap.add_apply, ← LinearMap.IsAlt.neg hAlt w (Quotient.out c₁).1]
        rw [show ⅟(2 : R) * -ω w (Quotient.out c₁).1 + ⅟(2 : R) * (ω (Quotient.out c₂).1 w + ω
          (Quotient.out c₂).1 (Quotient.out c₁).1) + ⅟(2 : R) * (ω w (Quotient.out c₁).1 + ω
          (Quotient.out c₂).1 (Quotient.out c₁).1) = ⅟(2 : R) * ω (Quotient.out c₂).1 w + ((2 : R) *
          ⅟(2 : R)) * ω (Quotient.out c₂).1 (Quotient.out c₁).1 by ring, mul_invOf_self, one_mul]
      rw [hPhase, ψ.map_add_eq_mul]
      ring
    · rfl]
  have hOrth (c₂ : B₂ ⧸ B₁.comap B₂.subtype) : (∑ c₁ : B₁ ⧸ B₂.comap B₁.subtype, ψ (ω (Quotient.out
    c₂).1 (Quotient.out c₁).1)) = if c₂ = 0 then (Nat.card (B₁ ⧸ B₂.comap B₁.subtype) : ℂ) else 0
    := by
    let χ : AddChar (B₁ ⧸ B₂.comap B₁.subtype) ℂ := ⟨fun c₁ ↦ Quotient.liftOn' c₁ (fun b₁ : B₁ ↦ ψ
      (ω (Quotient.out c₂).1 b₁.1)) fun a b hab ↦ by
          have hDiff : -a.1 + b.1 ∈ B₂ := QuotientAddGroup.leftRel_apply.mp hab
          rw [show b.1 = a.1 + (-a.1 + b.1) from (add_neg_cancel_left _ _).symm, map_add,
            ψ.map_add_eq_mul, hIsot₂ (Quotient.out c₂).2 _ hDiff, mul_one],
        (congrArg ψ (map_zero (ω (Quotient.out c₂).1))).trans ψ.map_zero_eq_one,
        fun x₁ x₂ ↦ by
          obtain ⟨a₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
          obtain ⟨a₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
          exact (congrArg ψ (map_add (ω (Quotient.out c₂).1) a₁.1 a₂.1)).trans (ψ.map_add_eq_mul _
            _)⟩
    have hEqχ (c₁ : B₁ ⧸ B₂.comap B₁.subtype) : ψ (ω (Quotient.out c₂).1 (Quotient.out c₁).1) = χ c₁
      := by
      conv_rhs => rw [← Submodule.Quotient.mk_out c₁]
      rfl
    simp_rw [hEqχ, char_orthog_sum χ, Nat.card_eq_fintype_card]
    refine if_congr ⟨fun hAll ↦ (Submodule.Quotient.mk_out c₂).symm.trans
      ((Submodule.Quotient.mk_eq_zero (B₁.comap B₂.subtype)).mpr ((SetLike.ext_iff.mp hSD₁ _).mp fun
      b₁ hb₁ ↦ hAll (Submodule.Quotient.mk ⟨b₁, hb₁⟩))), ?_⟩ rfl rfl
    rintro rfl c₁
    obtain ⟨b₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
    exact (isIsotropic_of_selfDual hSD₁) ((Submodule.Quotient.mk_eq_zero (B₁.comap B₂.subtype)).mp
      (Submodule.Quotient.mk_out 0)) b₁.1 b₁.2
  simp only [hOrth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hOut0 : (Quotient.out (0 : B₂ ⧸ B₁.comap B₂.subtype)).1 ∈ B₁ :=
    (Submodule.Quotient.mk_eq_zero (B₁.comap B₂.subtype)).mp (Submodule.Quotient.mk_out (0 : B₂ ⧸
    B₁.comap B₂.subtype))
  rw [hCov₁ w _ hOut0, ← mul_assoc, ← ψ.map_add_eq_mul, ← mul_add, ← LinearMap.IsAlt.neg hAlt w _,
    neg_add_cancel, mul_zero, ψ.map_zero_eq_one, one_mul, mul_comm]
private theorem sum_univ_eq_card_mul_latInner [Invertible (2 : R)] [Fintype W] {ψ : AddChar R ℂ} (hψ
    : IsUnitaryChar ψ) {B : Submodule R W} {φ₁ φ₂ : W → ℂ} (h₁ : IsLatCovariant ω ψ B φ₁) (h₂ :
    IsLatCovariant ω ψ B φ₂) : (∑ w : W, star (φ₁ w) * φ₂ w) = (Nat.card B : ℂ) * latInner B φ₁ φ₂
    := by
  classical
  unfold latInner
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ (fun w : W ↦
    (Submodule.Quotient.mk w : W ⧸ B))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_congr rfl fun w hw ↦ star_mul_eq_of_mk hψ h₁ h₂ (Finset.mem_filter.mp hw).2,
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have eFib : { w : W // (Submodule.Quotient.mk w : W ⧸ B) = q } ≃ B := ⟨fun w ↦ ⟨-Quotient.out q +
    w.1, (Submodule.Quotient.eq' B).mp ((Submodule.Quotient.mk_out q).trans w.2.symm)⟩, fun b ↦
    ⟨Quotient.out q + b.1, by
        rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, (Submodule.Quotient.mk_eq_zero
          B).mpr b.2, add_zero]⟩,
      fun _ ↦ Subtype.ext (add_neg_cancel_left _ _),
      fun _ ↦ Subtype.ext (neg_add_cancel_left _ _)⟩
  rw [← Fintype.card_of_subtype (Finset.filter _ Finset.univ) (fun _ ↦ Finset.mem_filter.trans
    (and_iff_right (Finset.mem_univ _))), ← Nat.card_eq_fintype_card, Nat.card_congr eFib]
private theorem sum_univ_intertwinerRaw [Invertible (2 : R)] (hAlt : ω.IsAlt) [Fintype W] {ψ :
    AddChar R ℂ} (hψ : IsUnitaryChar ψ) {B₁ B₂ : Submodule R W} {φ₁ φ₂ : W → ℂ} (hCov₂ :
    IsLatCovariant ω ψ B₂ φ₂) : (∑ w : W, star (latIntertwinerRaw ω ψ B₁ B₂ φ₁ w) * φ₂ w) =
    (Nat.card (B₂ ⧸ B₁.comap B₂.subtype) : ℂ) * ∑ u : W, star (φ₁ u) * φ₂ u := by
  classical
  cases nonempty_fintype (B₂ ⧸ B₁.comap B₂.subtype)
  unfold latIntertwinerRaw
  simp only [finsum_eq_sum_of_fintype, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans (∑ _c : B₂ ⧸ B₁.comap B₂.subtype, ∑ u : W, star (φ₁ u) * φ₂ u)
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.subRight (Quotient.out c).1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, star_mul']
    have hVal₂ := hCov₂ (u - (Quotient.out c).1) (Quotient.out c).1 (Quotient.out c).2
    rw [sub_add_cancel] at hVal₂
    rw [mul_comm (star (ψ _)), mul_assoc, star_of_unitary hψ, ← LinearMap.IsAlt.neg hAlt (u -
      (Quotient.out c).1) (Quotient.out c).1, mul_neg, neg_neg]
    exact congrArg (star (φ₁ u) * ·) hVal₂.symm
  · simp [Nat.card_eq_fintype_card]
private theorem latInner_intertwiner_left [Invertible (2 : R)] (hAlt : ω.IsAlt) [Finite W] {ψ :
    AddChar R ℂ} (hψ : IsUnitaryChar ψ) {B₁ B₂ : Submodule R W} (hIsot₁ : IsIsotropicLat ω ψ B₁)
    (hIsot₂ : IsIsotropicLat ω ψ B₂) {φ₁ φ₂ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁ φ₁) (hCov₂ :
    IsLatCovariant ω ψ B₂ φ₂) : latInner B₂ (latIntertwinerRaw ω ψ B₁ B₂ φ₁) φ₂ = latInner B₁ φ₁
    (latIntertwinerRaw ω ψ B₂ B₁ φ₂) := by
  cases nonempty_fintype W
  have hF₁₂ := finSubQuot B₁ B₂
  have hF₂₁ := finSubQuot B₂ B₁
  have hSumL : (Nat.card B₂ : ℂ) * latInner B₂ (latIntertwinerRaw ω ψ B₁ B₂ φ₁) φ₂ = (Nat.card (B₂ ⧸
    B₁.comap B₂.subtype) : ℂ) * ∑ u : W, star (φ₁ u) * φ₂ u := by
    rw [← sum_univ_eq_card_mul_latInner hψ (isLatCovar_intertwinerRaw hAlt hIsot₂ hCov₁) hCov₂,
      sum_univ_intertwinerRaw hAlt hψ hCov₂]
  have hSumR : (Nat.card B₁ : ℂ) * latInner B₁ φ₁ (latIntertwinerRaw ω ψ B₂ B₁ φ₂) = (Nat.card (B₁ ⧸
    B₂.comap B₁.subtype) : ℂ) * ∑ u : W, star (φ₁ u) * φ₂ u := by
    have hConj := sum_univ_intertwinerRaw (B₁ := B₂) (B₂ := B₁) hAlt hψ (φ₁ := φ₂) hCov₁
    have hCEq : (∑ w : W, star (φ₁ w) * latIntertwinerRaw ω ψ B₂ B₁ φ₂ w) = star (∑ w : W, star
      (latIntertwinerRaw ω ψ B₂ B₁ φ₂ w) * φ₁ w) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_mul', mul_comm]
    rw [← sum_univ_eq_card_mul_latInner hψ hCov₁ (isLatCovar_intertwinerRaw hAlt hIsot₁ hCov₂),
      hCEq, hConj, star_mul', star_natCast, star_sum]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [star_mul', mul_comm])
  rw [card_eq_card_quot_comap_mul_inf B₁ B₂, Nat.cast_mul, mul_assoc] at hSumL
  rw [card_eq_card_quot_comap_mul_inf B₂ B₁, inf_comm, Nat.cast_mul, mul_assoc] at hSumR
  have hNe (n : ℕ) (hn : 0 < n) : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact mul_left_cancel₀ (hNe _ Nat.card_pos) ((mul_left_cancel₀ (hNe _ Nat.card_pos) hSumL).trans
    (mul_left_cancel₀ (hNe _ Nat.card_pos) hSumR).symm)
/-- Unitarity of `latIntertwinerRaw` up to the lattice index `[B₁ : B₁ ∩ B₂]`. -/
theorem latInner_intertwiner_raw [Invertible (2 : R)] (hAlt : ω.IsAlt) [Finite W] {ψ : AddChar R ℂ}
    (hψ : IsUnitaryChar ψ) {B₁ B₂ : Submodule R W} (hSD₁ : IsSelfDual ω ψ B₁) (hIsot₂ :
    IsIsotropicLat ω ψ B₂) {φ₁ φ₂ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁ φ₁) (hCov₂ :
    IsLatCovariant ω ψ B₁ φ₂) : latInner B₂ (latIntertwinerRaw ω ψ B₁ B₂ φ₁) (latIntertwinerRaw ω ψ
    B₁ B₂ φ₂) = (Nat.card (B₁ ⧸ B₂.comap B₁.subtype) : ℂ) * latInner B₁ φ₁ φ₂ := by
  have hF₁₂ := finSubQuot B₁ B₂
  have hF₂₁ := finSubQuot B₂ B₁
  rw [latInner_intertwiner_left hAlt hψ (isIsotropic_of_selfDual hSD₁) hIsot₂ hCov₁
    (isLatCovar_intertwinerRaw hAlt hIsot₂ hCov₂), intertwinerRaw_comp_self hAlt hSD₁ hIsot₂ hCov₂]
  have hFQ : Finite (W ⧸ B₁) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  cases nonempty_fintype (W ⧸ B₁)
  unfold latInner
  simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exact `L^2`-isometry of `latIntertwiner` when `[B₁ : B₁ ∩ B₂] = q ^ d` and `1 < q`. -/
theorem latInner_intertwiner_self [Invertible (2 : R)] (hAlt : ω.IsAlt) [Finite W] {ψ : AddChar R ℂ}
    (hψ : IsUnitaryChar ψ) {q d : ℕ} (hq : 1 < q) {B₁ B₂ : Submodule R W} (hSD₁ : IsSelfDual ω ψ B₁)
    (hIsot₂ : IsIsotropicLat ω ψ B₂) (hIdx : Nat.card (B₁ ⧸ B₂.comap B₁.subtype) = q ^ d) {φ₁ φ₂ : W
    → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁ φ₁) (hCov₂ : IsLatCovariant ω ψ B₁ φ₂) : latInner B₂
    (latIntertwiner ω ψ q d B₁ B₂ φ₁) (latIntertwiner ω ψ q d B₁ B₂ φ₂) = latInner B₁ φ₁ φ₂ := by
  unfold latIntertwiner
  rw [latInner_smul_both, latInner_intertwiner_raw hAlt hψ hSD₁ hIsot₂ hCov₁ hCov₂, hIdx,
    RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, raoVol_sq_cast hq d, one_mul]
/-- Cyclic vacuum expansion of any `B`-covariant function modulo `B`. -/
theorem cyclic_vacuum_expansion [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B :
    Submodule R W} {φ : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) (w : W) : φ w = ∑ᶠ q : W ⧸ B, φ
    (Quotient.out q) * oscAct ω ψ ⟨-Quotient.out q, 0⟩ (latVacuum B) w := by
  classical
  rw [finsum_eq_single _ (Submodule.Quotient.mk w)]
  · have hb : -Quotient.out (Submodule.Quotient.mk w : W ⧸ B) + w ∈ B := (Submodule.Quotient.eq'
      B).mp (Submodule.Quotient.mk_out _)
    have hVal := hCov (Quotient.out (Submodule.Quotient.mk w : W ⧸ B)) _ hb
    rw [add_neg_cancel_left] at hVal
    simp only [oscAct_apply, zero_add, latVacuum,
      show w + -Quotient.out (Submodule.Quotient.mk w : W ⧸ B) ∈ B by rwa [add_comm], ↓reduceIte,
      mul_one]
    rw [hVal, map_neg, ← LinearMap.IsAlt.neg hAlt _ w, neg_neg, map_add, map_neg, hAlt _, neg_zero,
      zero_add, mul_comm]
  · exact fun q hq ↦ by simp [oscAct_apply, latVacuum, show w + -Quotient.out q ∉ B from fun m ↦
      hq ((Submodule.Quotient.mk_out q).symm.trans
        ((Submodule.Quotient.eq' B).mpr (by rwa [add_comm] at m)))]
/-- Schur's lemma: any `H(W)`-equivariant endomorphism on finite `W ⧸ B` acts as `T(1_B)(0)`. -/
theorem schur_scalar_equivariant [Invertible (2 : R)] (hAlt : ω.IsAlt) {ψ : AddChar R ℂ} {B :
    Submodule R W} [Finite (W ⧸ B)] (hSD : IsSelfDual ω ψ B) (T : (W → ℂ) →ₗ[ℂ] (W → ℂ)) (hCovT : ∀
    φ, IsLatCovariant ω ψ B φ → IsLatCovariant ω ψ B (T φ)) (hEquiv : ∀ (h : Heisenberg ω) (φ : W →
    ℂ), T (oscAct ω ψ h φ) = oscAct ω ψ h (T φ)) {φ : W → ℂ} (hCov : IsLatCovariant ω ψ B φ) : T φ =
    (T (latVacuum B) 0) • φ := by
  cases nonempty_fintype (W ⧸ B)
  have hVac : IsLatCovariant ω ψ B (latVacuum B) := ((latVacuum_mem_iff ω ψ B).mpr
    (isIsotropic_of_selfDual hSD)).1
  have hFixT : ∀ b ∈ B, oscAct ω ψ ⟨b, 0⟩ (T (latVacuum B)) = T (latVacuum B) := fun b hb ↦ by
    rw [← hEquiv ⟨b, 0⟩ (latVacuum B), oscAct_latVacuum_of_mem (isIsotropic_of_selfDual hSD) hb]
    simp
  have hTVac := eq_eval_zero_smul_vacuum hSD (hCovT (latVacuum B) hVac) hFixT
  have hDecomp : φ = ∑ q : W ⧸ B, φ (Quotient.out q) • oscAct ω ψ ⟨-Quotient.out q, 0⟩ (latVacuum B)
    := funext fun w ↦ by
    rw [cyclic_vacuum_expansion hAlt hCov w, finsum_eq_sum_of_fintype, Finset.sum_apply]
    rfl
  conv_lhs => rw [hDecomp]
  rw [map_sum]
  have hEach (q : W ⧸ B) : T (φ (Quotient.out q) • oscAct ω ψ ⟨-Quotient.out q, 0⟩ (latVacuum B)) =
    (T (latVacuum B) 0) • (φ (Quotient.out q) • oscAct ω ψ ⟨-Quotient.out q, 0⟩ (latVacuum B)) := by
    rw [map_smul, hEquiv, hTVac]
    ext w
    simp only [Pi.smul_apply, oscAct_apply, smul_eq_mul, latVacuum_zero]
    ring
  simp_rw [hEach, ← Finset.smul_sum, ← hDecomp]
/-- Transitivity cocycle identity `I_{B₂, B₃} (I_{B₁, B₂} φ) = c(B₁, B₂, B₃) • I_{B₁, B₃} φ`. -/
theorem latIntertwiner_comp [Invertible (2 : R)] (hAlt : ω.IsAlt) [Finite W] {ψ : AddChar R ℂ} {q
    d₁₂ d₂₃ d₁₃ : ℕ} (hq : 1 < q) {B₁ B₂ B₃ : Submodule R W} (hSD₁ : IsSelfDual ω ψ B₁) (hSD₂ :
    IsSelfDual ω ψ B₂) (hSD₃ : IsSelfDual ω ψ B₃) (hIdx₃₁ : Nat.card (B₃ ⧸ B₁.comap B₃.subtype) = q
    ^ d₁₃) {φ : W → ℂ} (hCov₁ : IsLatCovariant ω ψ B₁ φ) : latIntertwiner ω ψ q d₂₃ B₂ B₃
    (latIntertwiner ω ψ q d₁₂ B₁ B₂ φ) = raoTripleCocycle ω ψ q d₁₂ d₂₃ d₁₃ B₁ B₂ B₃ •
    latIntertwiner ω ψ q d₁₃ B₁ B₃ φ := by
  have hFWB₁ : Finite (W ⧸ B₁) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hF₁₂ := finSubQuot B₁ B₂
  have hF₂₃ := finSubQuot B₂ B₃
  have hF₃₁ := finSubQuot B₃ B₁
  have hF₁₃ := finSubQuot B₁ B₃
  let linI (d : ℕ) (A C : Submodule R W) : (W → ℂ) →ₗ[ℂ] (W → ℂ) :=
    { toFun := latIntertwiner ω ψ q d A C
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        have hFAC := finSubQuot A C
        cases nonempty_fintype (C ⧸ A.comap C.subtype)
        simp [latIntertwiner, latIntertwinerRaw, finsum_eq_sum_of_fintype, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        have hFAC := finSubQuot A C
        cases nonempty_fintype (C ⧸ A.comap C.subtype)
        simp [latIntertwiner, latIntertwinerRaw, finsum_eq_sum_of_fintype, Finset.mul_sum,
          mul_left_comm] }
  let T : (W → ℂ) →ₗ[ℂ] (W → ℂ) := (linI d₁₃ B₃ B₁).comp ((linI d₂₃ B₂ B₃).comp (linI d₁₂ B₁ B₂))
  have hApplied := congrArg (linI d₁₃ B₁ B₃) (schur_scalar_equivariant hAlt hSD₁ T (fun _ hf ↦
    isLatCovar_intertwiner hAlt (isIsotropic_of_selfDual hSD₁) (isLatCovar_intertwiner hAlt
    (isIsotropic_of_selfDual hSD₃) (isLatCovar_intertwiner hAlt (isIsotropic_of_selfDual hSD₂) hf)))
    (fun h f ↦ by
      dsimp only [T, linI, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [latIntertwiner_oscAct, latIntertwiner_oscAct, latIntertwiner_oscAct]) hCov₁)
  rw [map_smul] at hApplied
  have hInvL (g : W → ℂ) (hg : IsLatCovariant ω ψ B₃ g) : latIntertwiner ω ψ q d₁₃ B₁ B₃
    (latIntertwiner ω ψ q d₁₃ B₃ B₁ g) = g := by
    change (linI d₁₃ B₁ B₃) ((raoVolFactor q d₁₃ : ℂ) • latIntertwinerRaw ω ψ B₃ B₁ g) = g
    rw [map_smul]
    dsimp only [linI, LinearMap.coe_mk, AddHom.coe_mk, latIntertwiner]
    rw [intertwinerRaw_comp_self hAlt hSD₃ (isIsotropic_of_selfDual hSD₁) hg, hIdx₃₁, smul_smul,
      smul_smul, raoVol_sq_cast hq d₁₃, one_smul]
  dsimp only [T, linI, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk] at hApplied
  rwa [hInvL _ (isLatCovar_intertwiner hAlt (isIsotropic_of_selfDual hSD₃) (isLatCovar_intertwiner
    hAlt (isIsotropic_of_selfDual hSD₂) hCov₁))] at hApplied
/-- Unit modulus `‖c(B₁, B₂, B₃)‖ = 1` of the Rao-Maslov triple cocycle. -/
theorem norm_raoTripleCocycle [Invertible (2 : R)] (hAlt : ω.IsAlt) [Finite W] {ψ : AddChar R ℂ} (hψ
    : IsUnitaryChar ψ) {q d₁₂ d₂₃ d₁₃ : ℕ} (hq : 1 < q) {B₁ B₂ B₃ : Submodule R W} (hSD₁ :
    IsSelfDual ω ψ B₁) (hSD₂ : IsSelfDual ω ψ B₂) (hSD₃ : IsSelfDual ω ψ B₃) (hIdx₁₂ : Nat.card (B₁
    ⧸ B₂.comap B₁.subtype) = q ^ d₁₂) (hIdx₂₃ : Nat.card (B₂ ⧸ B₃.comap B₂.subtype) = q ^ d₂₃)
    (hIdx₁₃ : Nat.card (B₁ ⧸ B₃.comap B₁.subtype) = q ^ d₁₃) (hIdx₃₁ : Nat.card (B₃ ⧸ B₁.comap
    B₃.subtype) = q ^ d₁₃) : ‖raoTripleCocycle ω ψ q d₁₂ d₂₃ d₁₃ B₁ B₂ B₃‖ = 1 := by
  have hF₁₂ := finSubQuot B₁ B₂
  have hVac : IsLatCovariant ω ψ B₁ (latVacuum B₁) := ((latVacuum_mem_iff ω ψ B₁).mpr
    (isIsotropic_of_selfDual hSD₁)).1
  have hCov₁₂ := isLatCovar_intertwiner hAlt (isIsotropic_of_selfDual hSD₂) (q := q) (d := d₁₂) hVac
  have hComp := latIntertwiner_comp (d₁₂ := d₁₂) (d₂₃ := d₂₃) hAlt hq hSD₁ hSD₂ hSD₃ hIdx₃₁ hVac
  have hEq := congrArg (fun f ↦ latInner B₃ f f) hComp
  rw [latInner_intertwiner_self hAlt hψ hq hSD₂ (isIsotropic_of_selfDual hSD₃) hIdx₂₃ hCov₁₂ hCov₁₂,
    latInner_intertwiner_self hAlt hψ hq hSD₁ (isIsotropic_of_selfDual hSD₂) hIdx₁₂ hVac hVac,
    latInner_smul_both, latInner_intertwiner_self hAlt hψ hq hSD₁ (isIsotropic_of_selfDual hSD₃)
    hIdx₁₃ hVac hVac, latInner_vacuum_self, mul_one, mul_comm, RCLike.star_def, Complex.mul_conj']
    at hEq
  have hSq : ‖raoTripleCocycle ω ψ q d₁₂ d₂₃ d₁₃ B₁ B₂ B₃‖ ^ 2 = 1 := by exact_mod_cast hEq.symm
  nlinarith [norm_nonneg (raoTripleCocycle ω ψ q d₁₂ d₂₃ d₁₃ B₁ B₂ B₃)]
end IntertwinerCovar
section SchrodSymp
variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
/-- Classical Schrodinger action of `H(X × Y)` on functions `f : X → ℂ`. -/
def schrodAct [Invertible (2 : R)] (β : X →ₗ[R] Y →ₗ[R] R) (ψ : AddChar R ℂ) (h : Heisenberg
    (polarizedSympForm β)) (f : X → ℂ) : X → ℂ := fun x ↦ ψ (h.central + β x h.vec.2 + ⅟(2 : R) * β
    h.vec.1 h.vec.2) * f (x + h.vec.1)
/-- Lattice-to-Schrodinger intertwining operator via evaluation of `I_{B, {0}×Y}` on `X × {0}`. -/
noncomputable def latToSchrod [Invertible (2 : R)] (β : X →ₗ[R] Y →ₗ[R] R) (ψ : AddChar R ℂ) (q d :
    ℕ) (B : Submodule R (X × Y)) (φ : X × Y → ℂ) : X → ℂ := fun x ↦ latIntertwiner
    (polarizedSympForm β) ψ q d B (lagrSubY R) φ (x, 0)
/-- Exact `H(X × Y)`-equivariance of the lattice-to-Schrodinger intertwiner `latToSchrod`. -/
theorem latToSchrod_oscAct [Invertible (2 : R)] (β : X →ₗ[R] Y →ₗ[R] R) {ψ : AddChar R ℂ} (q d : ℕ)
    (B : Submodule R (X × Y)) [Finite ((lagrSubY R : Submodule R (X × Y)) ⧸ B.comap (lagrSubY
    R).subtype)] (h : Heisenberg (polarizedSympForm β)) {φ : X × Y → ℂ} (hCov : IsLatCovariant
    (polarizedSympForm β) ψ B φ) : latToSchrod β ψ q d B (oscAct (polarizedSympForm β) ψ h φ) =
    schrodAct β ψ h (latToSchrod β ψ q d B φ) := by
  have hIsotY : IsIsotropicLat (polarizedSympForm β) ψ (lagrSubY R : Submodule R (X × Y)) := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    simp [polarizedSympForm_apply]
  have hCovI := isLatCovar_intertwiner (isAlt_polarizedSympForm β) hIsotY (q := q) (d := d) hCov
  ext x
  unfold latToSchrod
  rw [latIntertwiner_oscAct]
  simp only [oscAct_apply, schrodAct, polarizedSympForm_apply, map_zero, sub_zero]
  rw [show (x, (0 : Y)) + h.vec = (x + h.vec.1, (0 : Y)) + ((0 : X), h.vec.2) from Prod.ext
    (by simp) (by simp), hCovI (x + h.vec.1, 0) (0, h.vec.2) ⟨h.vec.2, rfl⟩]
  simp only [polarizedSympForm_apply, map_add, LinearMap.add_apply, map_zero, sub_zero, ← mul_assoc,
    ← ψ.map_add_eq_mul]
  exact congrArg (· * _) (congrArg ψ (by
    rw [show h.central + ⅟(2 : R) * β x h.vec.2 + ⅟(2 : R) * (β x h.vec.2 + β h.vec.1 h.vec.2) =
      h.central + ((2 : R) * ⅟(2 : R)) * β x h.vec.2 + ⅟(2 : R) * β h.vec.1 h.vec.2 by ring,
      mul_invOf_self, one_mul]))
end SchrodSymp
/-- Symplectic linear equivalence predicate `∀ w₁ w₂, ω (g w₁) (g w₂) = ω w₁ w₂`. -/
def IsSympEquiv (ω : LinearMap.BilinForm R W) (g : W ≃ₗ[R] W) : Prop := ∀ w₁ w₂ : W, ω (g w₁) (g w₂)
    = ω w₁ w₂
/-- Heisenberg group automorphism `(w, t) ↦ (g w, t)` induced by a symplectic equivalence `g`. -/
def heisSympAut {ω : LinearMap.BilinForm R W} [Invertible (2 : R)] (g : W ≃ₗ[R] W) (hg : IsSympEquiv
    ω g) : Heisenberg ω ≃* Heisenberg ω := ⟨⟨fun h ↦ ⟨g h.vec, h.central⟩, fun h ↦ ⟨g.symm h.vec,
    h.central⟩, fun h ↦ Heisenberg.ext (g.symm_apply_apply h.vec) rfl, fun h ↦ Heisenberg.ext
    (g.apply_symm_apply h.vec) rfl⟩, fun h₁ h₂ ↦ Heisenberg.ext (map_add g h₁.vec h₂.vec) (by simp
    [hg h₁.vec h₂.vec])⟩
/-- Geometric pullback `(sympPull g φ)(w) = φ(g⁻¹ w)` of a lattice oscillator vector. -/
def sympPull (g : W ≃ₗ[R] W) (φ : W → ℂ) : W → ℂ := fun w ↦ φ (g.symm w)
/-- Weil covariance `sympPull g (oscAct h φ) = oscAct (g · h) (sympPull g φ)` for `g ∈ Sp(W)`. -/
theorem sympPull_oscAct {ω : LinearMap.BilinForm R W} [Invertible (2 : R)] (ψ : AddChar R ℂ) {g : W
    ≃ₗ[R] W} (hg : IsSympEquiv ω g) (h : Heisenberg ω) (φ : W → ℂ) : sympPull g (oscAct ω ψ h φ) =
    oscAct ω ψ (heisSympAut g hg h) (sympPull g φ) :=
  funext fun w ↦ by
    simp only [sympPull, oscAct_apply, heisSympAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, map_add,
      g.symm_apply_apply, ← hg (g.symm w) h.vec, g.apply_symm_apply]
/-- Symplectic pullback transports the lattice vacuum `1_B` to `1_{g B}`. -/
theorem sympPull_latVacuum (g : W ≃ₗ[R] W) (B : Submodule R W) : sympPull g (latVacuum B) =
    latVacuum (B.map g.toLinearMap) := by
  classical
  exact funext fun w ↦ if_congr ⟨fun h ↦ ⟨g.symm w, h, g.apply_symm_apply w⟩, fun ⟨u, hu, hgu⟩ ↦ hgu
    ▸ (g.symm_apply_apply u).symm ▸ hu⟩ rfl rfl
/-- Unramified vacuum stabilization under any `g ∈ Sp(W)` satisfying `g B = B`. -/
theorem sympStab_preserves_vacuum {ω : LinearMap.BilinForm R W} [Invertible (2 : R)] (hAlt :
    ω.IsAlt) {ψ : AddChar R ℂ} {q : ℕ} {B : Submodule R W} (hIsot : IsIsotropicLat ω ψ B) {g : W
    ≃ₗ[R] W} (hStab : B.map g.toLinearMap = B) : sympPull g (latVacuum B) = latVacuum B ∧
    latIntertwiner ω ψ q 0 B B (sympPull g (latVacuum B)) = latVacuum B := by
  have hPull : sympPull g (latVacuum B) = latVacuum B := by rw [sympPull_latVacuum, hStab]
  refine ⟨hPull, hPull.symm ▸ funext fun w ↦ ?_⟩
  unfold latIntertwiner latIntertwinerRaw raoVolFactor
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, Pi.smul_apply,
    one_smul]
  rw [finsum_eq_single _ (0 : B ⧸ B.comap B.subtype)]
  · rw [((latVacuum_mem_iff ω ψ B).mpr hIsot).1 w _ (Quotient.out (0 : B ⧸ B.comap B.subtype)).2, ←
      mul_assoc, ← ψ.map_add_eq_mul, ← mul_add, ← LinearMap.IsAlt.neg hAlt w _, neg_add_cancel,
      mul_zero, ψ.map_zero_eq_one, one_mul]
  · rintro c hc
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact absurd ((Submodule.Quotient.mk_eq_zero (B.comap B.subtype)).mpr a.2) hc
end LatticeOscillator
/-! ### Section 6: Concrete classical ground realizations and sharpness counterexamples -/
/-- Negation linear equivalence `w ↦ -w` on an `R`-module `W`. -/
def negLinEquiv (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W] : W ≃ₗ[R] W := ⟨⟨⟨fun w ↦
    -w, neg_add⟩, fun _ _ ↦ by simp⟩, fun w ↦ -w, neg_neg, neg_neg⟩
/-- Ground ternary unramified quadratic parameter tuple `(p = 3, q_v = 9, m = 2, r = 4)`. -/
def ternaryQuadParam : UnramifiedQuadParam := ⟨3, 9, 2, 4⟩
/-- Ground quintic unramified quadratic parameter tuple `(p = 5, q_v = 25, m = 3, r = 2)`. -/
def quinticQuadParam : UnramifiedQuadParam := ⟨5, 25, 3, 2⟩
/-- Ground septic unramified quadratic parameter tuple `(p = 7, q_v = 49, m = 4, r = 3)`. -/
def septicQuadParam : UnramifiedQuadParam := ⟨7, 49, 4, 3⟩
/-- Concrete nonsingular Gram weight pair over `ZMod 3` of ranks `(2, 3)`. -/
def gramModThree : TraceSympGram 2 3 (ZMod 3) := ⟨fun i ↦ ((i.val + 1 : ℕ) : ZMod 3), fun j ↦
    ((j.val % 2 + 1 : ℕ) : ZMod 3)⟩
/-- Concrete nonsingular Gram weight pair over `ZMod 5` of ranks `(3, 2)`. -/
def gramModFive : TraceSympGram 3 2 (ZMod 5) := ⟨fun i ↦ ((i.val + 1 : ℕ) : ZMod 5), fun j ↦ ((2 *
    j.val + 1 : ℕ) : ZMod 5)⟩
/-- Concrete nonsingular Gram weight pair over `ZMod 7` of ranks `(4, 3)`. -/
def gramModSeven : TraceSympGram 4 3 (ZMod 7) := ⟨fun i ↦ ((i.val + 1 : ℕ) : ZMod 7), fun j ↦
    ((j.val + 2 : ℕ) : ZMod 7)⟩
/-- Concrete non-central Heisenberg element over `gramModThree` (`p = 3`). -/
def heisModThree : Heisenberg (traceSympForm gramModThree) := ⟨(fun u ↦ ((u.1.val + u.2.val + 1 : ℕ)
    : ZMod 3), fun u ↦ ((2 * u.1.val + u.2.val + 1 : ℕ) : ZMod 3)), 2⟩
/-- Concrete non-central Heisenberg element over `gramModFive` (`p = 5`). -/
def heisModFive : Heisenberg (traceSympForm gramModFive) := ⟨(fun u ↦ ((u.1.val + 2 * u.2.val + 1 :
    ℕ) : ZMod 5), fun u ↦ ((3 * u.1.val + u.2.val + 2 : ℕ) : ZMod 5)), 3⟩
/-- Concrete non-central Heisenberg element over `gramModSeven` (`p = 7`). -/
def heisModSeven : Heisenberg (traceSympForm gramModSeven) := ⟨(fun u ↦ ((2 * u.1.val + u.2.val + 1
    : ℕ) : ZMod 7), fun u ↦ ((u.1.val + 4 * u.2.val + 2 : ℕ) : ZMod 7)), 5⟩
/-- Ground verification of `IsUnramifiedQuad` and symplectic rank for `ternaryQuadParam`. -/
theorem oddQuad_ternary_ground : IsUnramifiedQuad ternaryQuadParam ∧ sympRank ternaryQuadParam = 16
    := ⟨⟨by decide, ⟨1, by decide⟩, by decide, ⟨4, by decide⟩, by decide⟩, rfl⟩
/-- Ground verification of `IsUnramifiedQuad` and symplectic rank for `quinticQuadParam`. -/
theorem oddQuad_quintic_ground : IsUnramifiedQuad quinticQuadParam ∧ sympRank quinticQuadParam = 12
    := ⟨⟨by decide, ⟨2, by decide⟩, by decide, ⟨12, by decide⟩, by decide⟩, rfl⟩
/-- Ground verification of `IsUnramifiedQuad` and symplectic rank for `septicQuadParam`. -/
theorem oddQuad_septic_ground : IsUnramifiedQuad septicQuadParam ∧ sympRank septicQuadParam = 24 :=
    ⟨⟨by decide, ⟨3, by decide⟩, by decide, ⟨24, by decide⟩, by decide⟩, rfl⟩
private theorem nonsing_of_ne_zero {m r p : ℕ} (hp : Nat.Prime p) {G : TraceSympGram m r (ZMod p)}
    (h₁ : ∀ i, G.hermWeight i ≠ 0) (h₂ : ∀ j, G.skewWeight j ≠ 0) : IsNonsingGram G := by
  have hF : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨fun i ↦ isUnit_iff_ne_zero.mpr (h₁ i), fun j ↦ isUnit_iff_ne_zero.mpr (h₂ j)⟩
/-- Ground verification of `IsNonsingGram` for `gramModThree`. -/
theorem nonsingGram_three_ground : IsNonsingGram gramModThree := nonsing_of_ne_zero (by decide)
    (by decide) (by decide)
/-- Ground verification of `IsNonsingGram` for `gramModFive`. -/
theorem nonsingGram_five_ground : IsNonsingGram gramModFive := nonsing_of_ne_zero (by decide)
    (by decide) (by decide)
/-- Ground verification of `IsNonsingGram` for `gramModSeven`. -/
theorem nonsingGram_seven_ground : IsNonsingGram gramModSeven := nonsing_of_ne_zero (by decide)
    (by decide) (by decide)
/-- Ground verification of non-centrality for `heisModThree`, `heisModFive`, and `heisModSeven`. -/
theorem heis_producers_ground : (heisModThree.vec ≠ 0 ∧ heisModThree.central = 2) ∧ (heisModFive.vec
    ≠ 0 ∧ heisModFive.central = 3) ∧ (heisModSeven.vec ≠ 0 ∧ heisModSeven.central = 5) := ⟨⟨fun h ↦
    absurd (congrFun (congrArg Prod.fst h) (0, 0)) (by decide), rfl⟩, ⟨fun h ↦ absurd (congrFun
    (congrArg Prod.fst h) (0, 0)) (by decide), rfl⟩, ⟨fun h ↦ absurd (congrFun (congrArg Prod.fst h)
    (0, 0)) (by decide), rfl⟩⟩
/-- Concrete ground realization of `IsUnitaryChar`, `IsFaithfulChar`, and `IsSympEquiv`. -/
theorem unitary_symp_ground : IsUnitaryChar (ZMod.stdAddChar (N := 3)) ∧ IsFaithfulChar
    (ZMod.stdAddChar (N := 3)) ∧ IsSympEquiv (traceSympForm gramModThree) (negLinEquiv (ZMod 3) _) ∧
    (2 : ZMod 3) * (@invTwoPrime 3 ⟨by decide⟩ (by decide)).invOf = 1 := ⟨isUnitary_stdAddChar 3,
    isFaithful_stdAddChar 3, fun _ _ ↦ by simp [negLinEquiv], (@invTwoPrime 3 ⟨by decide⟩
    (by decide)).mul_invOf_self⟩
/-- Scoped invertible-`2` instance on `ZMod (3^2)` for concrete ternary adic oscillator checks. -/
scoped instance instInvNine : Invertible (2 : ZMod (3 ^ 2)) := invTwoOdd 9 ⟨4, by decide⟩
/-- Ground realization of `IsSelfDual`, `IsIsotropicLat`, `IsPolarizedLat`, and `IsCharMul`. -/
theorem adic_lat_ground : IsSelfDual (traceSympForm (adicUnitGram 3 2 2)) ZMod.stdAddChar
    (adicBalancedLat 3 2 2) ∧ IsIsotropicLat (traceSympForm (adicUnitGram 3 2 2)) ZMod.stdAddChar
    (adicBalancedLat 3 2 2) ∧ IsPolarizedLat (adicBalancedLat 3 2 2) ∧ IsCharMul (traceSympForm
    (adicUnitGram 3 2 2)) ZMod.stdAddChar (adicBalancedLat 3 2 2) := by
  have hSD := isSelfDual_adicBalanced 3 2 2 (by decide) (isNonsing_adicUnitGram 3 2 2)
  have hIsot := isIsotropic_of_selfDual hSD
  exact ⟨hSD, hIsot, isPolarized_adicBalanced 3 2 2, (isCharMul_iff_isotropic _ _ _).mpr hIsot⟩
/-- Ground realization of `IsLatCovariant`, `HasFinSupp`, and `latOscSubmodule`. -/
theorem adic_osc_ground : IsLatCovariant (traceSympForm (adicUnitGram 3 2 2)) ZMod.stdAddChar
    (adicBalancedLat 3 2 2) (latVacuum (adicBalancedLat 3 2 2)) ∧ HasFinSupp (adicBalancedLat 3 2 2)
    (latVacuum (adicBalancedLat 3 2 2)) ∧ heisLatChar _ _ adic_lat_ground.2.1 1 = 1 ∧ oscRepHom
    (isAlt_traceSympForm (adicUnitGram 3 2 2)) ZMod.stdAddChar (adicBalancedLat 3 2 2) 1 = 1 ∧
    latFixedEquiv adic_lat_ground.1 0 = 0 := by
  have hMem := (latVacuum_mem_iff _ _ (adicBalancedLat 3 2 2)).mpr adic_lat_ground.2.1
  exact ⟨hMem.1, hMem.2, map_one _, map_one _, map_zero _⟩
/-- Sharpness (i): super-self-dual `π_v⁻¹ B_v` fails character multiplicativity on `H(B)`. -/
theorem not_charMul_adicSuper {q m r : ℕ} [NeZero q] (hq : 1 < q) [Invertible (2 : ZMod (q ^ 2))]
    (hm : 1 ≤ m) (hr : 1 ≤ r) {G : TraceSympGram m r (ZMod (q ^ 2))} (hG : IsNonsingGram G) : ¬
    IsCharMul (traceSympForm G) ZMod.stdAddChar (adicSuperLat q m r) := by
  classical
  have hNe2 : NeZero (q ^ 2) := ⟨Nat.ne_of_gt (by nlinarith)⟩
  have hNontriv : Nontrivial (ZMod (q ^ 2)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt (by nlinarith))
  rw [isCharMul_iff_isotropic]
  intro hIsot
  let u₀ : Fin m × Fin r := (⟨0, hm⟩, ⟨0, hr⟩)
  let e : Fin m × Fin r → ZMod (q ^ 2) := fun v ↦ if v = u₀ then 1 else 0
  have hEval := hIsot (Submodule.mem_top : (e, (0 : Fin m × Fin r → ZMod (q ^ 2))) ∈ _) (0, e)
    Submodule.mem_top
  simp only [e, traceSympForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hEval
  exact ((hG.1 u₀.1).mul (hG.2 u₀.2)).ne_zero (stdChar_zero hEval)
/-- Sharpness (ii): for `p = 2`, `2` is non-invertible and no alternating form splits `ω`. -/
theorem sharp_dyadic_no_alt_split : ¬ IsUnit (2 : ZMod 2) ∧ ¬ ∃ c : LinearMap.BilinForm (ZMod 2)
    (ZMod 2 × ZMod 2), c.IsAlt ∧ ∀ w₁ w₂ : ZMod 2 × ZMod 2, c w₁ w₂ - c w₂ w₁ = polarizedSympForm
    (LinearMap.mul (ZMod 2) (ZMod 2)) w₁ w₂ := by
  refine ⟨by decide, fun ⟨c, hcAlt, hcSplit⟩ ↦ ?_⟩
  have hAltS : c ((1, 0) + (0, 1)) ((1, 0) + (0, 1)) = 0 := hcAlt _
  simp only [map_add, LinearMap.add_apply, hcAlt (1, 0), hcAlt (0, 1), zero_add, add_zero] at hAltS
  have hDiff := hcSplit (1, 0) (0, 1)
  rw [show c (1, 0) (0, 1) - c (0, 1) (1, 0) = (c (0, 1) (1, 0) + c (1, 0) (0, 1)) - (2 : ZMod 2) *
    c (0, 1) (1, 0) by ring, hAltS, show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] at hDiff
  exact absurd hDiff (by decide)
/-- Sharpness (iii): unnormalized lattice averaging scales squared norm by `q ^ (m * r) > 1`. -/
theorem sharp_unnorm_not_isometry {q m r : ℕ} [NeZero q] (hq : 1 < q) [Invertible (2 : ZMod (q ^
    2))] (hm : 1 ≤ m) (hr : 1 ≤ r) {G : TraceSympGram m r (ZMod (q ^ 2))} (hG : IsNonsingGram G) :
    latNormSq (lagrSubY (ZMod (q ^ 2))) (latIntertwinerRaw (traceSympForm G) ZMod.stdAddChar
    (adicBalancedLat q m r) (lagrSubY (ZMod (q ^ 2))) (latVacuum (adicBalancedLat q m r))) = (q : ℝ)
    ^ (m * r) ∧ latNormSq (lagrSubY (ZMod (q ^ 2))) (latIntertwinerRaw (traceSympForm G)
    ZMod.stdAddChar (adicBalancedLat q m r) (lagrSubY (ZMod (q ^ 2))) (latVacuum (adicBalancedLat q
    m r))) ≠ latNormSq (adicBalancedLat q m r) (latVacuum (adicBalancedLat q m r)) := by
  have hPosQ : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  have hNe2 : NeZero (q ^ 2) := ⟨Nat.ne_of_gt (pow_pos hPosQ 2)⟩
  let B₁ := adicBalancedLat q m r
  let B₂ : Submodule (ZMod (q ^ 2)) ((Fin m × Fin r → ZMod (q ^ 2)) × (Fin m × Fin r → ZMod (q ^
    2))) := lagrSubY (ZMod (q ^ 2))
  have hSD₁ := isSelfDual_adicBalanced q m r hq hG
  have hIsot₂ : IsIsotropicLat (traceSympForm G) ZMod.stdAddChar B₂ := by
    rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    simp [traceSympForm, polarizedSympForm_apply]
  have hVac := ((latVacuum_mem_iff _ _ B₁).mpr (isIsotropic_of_selfDual hSD₁)).1
  have hInner := latInner_intertwiner_raw (isAlt_traceSympForm G) (isUnitary_stdAddChar (q ^ 2))
    hSD₁ hIsot₂ hVac hVac
  rw [latInner_vacuum_self, mul_one] at hInner
  let eQuot : (B₁ ⧸ B₂.comap B₁.subtype) ≃ adicBlockLat q m r := ⟨fun c ↦ Quotient.liftOn' c (fun p
    ↦ ⟨p.1.1, p.2.1⟩) fun a b hab ↦ Subtype.ext (by
        rcases (QuotientAddGroup.leftRel_apply.mp hab : (-a.1.1 + b.1.1, -a.1.2 + b.1.2) ∈ B₂) with
          ⟨_, hEq⟩
        exact neg_add_eq_zero.mp (congrArg Prod.fst hEq).symm),
      fun a ↦ Submodule.Quotient.mk ⟨(a.1, 0), ⟨a.2, Submodule.zero_mem _⟩⟩,
      fun c ↦ by
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        exact (Submodule.Quotient.eq' _).mpr ⟨p.1.2, Prod.ext (neg_add_cancel p.1.1).symm
          (by simp)⟩,
      fun _ ↦ rfl⟩
  have hNormV : latNormSq B₂ (latIntertwinerRaw (traceSympForm G) ZMod.stdAddChar B₁ B₂ (latVacuum
    B₁)) = (q : ℝ) ^ (m * r) := by
    rw [latNormSq, hInner, (Nat.card_congr eQuot).trans (natCard_adicBlockLat q m r hq),
      Complex.natCast_re, Nat.cast_pow]
  refine ⟨hNormV, ?_⟩
  rw [hNormV, latNormSq_vacuum_self]
  exact ne_of_gt (one_lt_pow₀ (by exact_mod_cast hq) (Nat.ne_of_gt (Nat.mul_pos hm hr)))
end RepresentationTheory.PadicGroups.RaoLatticeOscillator
