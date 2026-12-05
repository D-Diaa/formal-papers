module

public import PaperLib.Geometry.Building.UnitaryTree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Ring.Equiv

/-!
# Unitary Torus Centralizer Structure and Involution Norm-1 Decompositions

Formalizes the norm-1 subgroup of commutative rings with involution, the canonical orbit
decomposition of finite products of rings under idempotent-permuting involutions into fixed
norm-1 factors and hyperbolic unit factors, the Hermitian adjoint involution on matrix algebras,
and the structure theorem identifying regular semisimple centralizers in `BruhatTits.unitaryGroup`
with unitary elements of `E[γ]`, all unconditionally under standard Lean axioms.
-/

public section
namespace PaperLib.UnitaryEndoscopy
open Matrix BruhatTits

/-! ### Part 1: Involution Algebras, Norm-1 Tori, and Regular Semisimple Centralizers -/

section InvolutionNormOne
variable {A B : Type*} [CommRing A] [CommRing B]

/-- The norm-1 subgroup `{a ∈ Aˣ | τ(a) * a = 1}` of `(A, τ)`. -/
def involutionNormOne (τ : A ≃+* A) : Subgroup Aˣ where
  carrier := {a : Aˣ | Units.map τ.toMonoidHom a * a = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [mul_mul_mul_comm, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢; rw [← mul_inv, ha, inv_one]

theorem involutionNormOne_def (τ : A ≃+* A) :
    (involutionNormOne τ : Set Aˣ) = {a : Aˣ | Units.map τ.toMonoidHom a * a = 1} := by rfl

@[simp] theorem mem_involutionNormOne_iff {τ : A ≃+* A} {a : Aˣ} :
    a ∈ involutionNormOne τ ↔ Units.map τ.toMonoidHom a * a = 1 := by rfl

theorem mem_involutionNormOne_val_iff {τ : A ≃+* A} {a : Aˣ} :
    a ∈ involutionNormOne τ ↔ τ (a : A) * (a : A) = 1 := by
  rw [mem_involutionNormOne_iff, Units.ext_iff]; rfl

/-- An equivariant ring isomorphism induces a multiplicative isomorphism of norm-1 subgroups. -/
def involutionNormOneCongr {τA : A ≃+* A} {τB : B ≃+* B} (e : A ≃+* B)
    (he : ∀ x : A, e (τA x) = τB (e x)) : involutionNormOne τA ≃* involutionNormOne τB where
  toFun a := ⟨Units.map e.toMonoidHom a.1, mem_involutionNormOne_val_iff.mpr (by
    change τB (e a.1) * e a.1 = 1
    rw [← he, ← map_mul, mem_involutionNormOne_val_iff.mp a.2, map_one])⟩
  invFun b := ⟨Units.map e.symm.toMonoidHom b.1, mem_involutionNormOne_val_iff.mpr (by
    change τA (e.symm b.1) * e.symm b.1 = 1; apply e.injective
    rw [map_mul, he, e.apply_symm_apply, map_one]; exact mem_involutionNormOne_val_iff.mp b.2)⟩
  left_inv a := by ext; exact e.symm_apply_apply (a.1 : A)
  right_inv b := by ext; exact e.apply_symm_apply (b.1 : B)
  map_mul' a b := by ext; exact map_mul e (a.1 : A) (b.1 : A)

@[simp] theorem coe_involutionNormOneCongr_apply {τA : A ≃+* A} {τB : B ≃+* B} (e : A ≃+* B)
    (he : ∀ x : A, e (τA x) = τB (e x)) (a : involutionNormOne τA) :
    ((involutionNormOneCongr e he a : Bˣ) : B) = e (a.1 : A) := by rfl

/-- Product decomposition of `involutionNormOne` for two involution rings. -/
def involutionNormOneProdEquiv (τA : A ≃+* A) (τB : B ≃+* B) :
    involutionNormOne (RingEquiv.prodCongr τA τB) ≃*
      involutionNormOne τA × involutionNormOne τB where
  toFun u :=
    (⟨(MulEquiv.prodUnits u.1).1,
      mem_involutionNormOne_val_iff.mpr (congrArg Prod.fst (mem_involutionNormOne_val_iff.mp u.2))⟩,
     ⟨(MulEquiv.prodUnits u.1).2,
      mem_involutionNormOne_val_iff.mpr (congrArg Prod.snd (mem_involutionNormOne_val_iff.mp u.2))⟩)
  invFun p := ⟨MulEquiv.prodUnits.symm (p.1.1, p.2.1), mem_involutionNormOne_val_iff.mpr
    (Prod.ext (mem_involutionNormOne_val_iff.mp p.1.2) (mem_involutionNormOne_val_iff.mp p.2.2))⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

/-- Componentwise ring equivalence on an indexed product of commutative rings. -/
@[expose] def piRingEquiv {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)] (τ : ∀ i, R i ≃+* R i) :
    (∀ i, R i) ≃+* (∀ i, R i) where
  toFun f i := τ i (f i); invFun f i := (τ i).symm (f i)
  left_inv f := funext fun i ↦ (τ i).symm_apply_apply (f i)
  right_inv f := funext fun i ↦ (τ i).apply_symm_apply (f i)
  map_mul' f g := funext fun i ↦ map_mul (τ i) (f i) (g i)
  map_add' f g := funext fun i ↦ map_add (τ i) (f i) (g i)

@[simp] theorem piRingEquiv_apply {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (τ : ∀ i, R i ≃+* R i) (f : ∀ i, R i) (i : I) : piRingEquiv τ f i = τ i (f i) := by rfl

/-- Indexed-product decomposition of `involutionNormOne`. -/
def involutionNormOnePiEquiv {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
    (τ : ∀ i, R i ≃+* R i) :
    involutionNormOne (piRingEquiv τ) ≃* ∀ i, involutionNormOne (τ i) where
  toFun u i := ⟨MulEquiv.piUnits u.1 i,
    mem_involutionNormOne_val_iff.mpr (congrFun (mem_involutionNormOne_val_iff.mp u.2) i)⟩
  invFun f := ⟨MulEquiv.piUnits.symm fun i ↦ (f i).1,
    mem_involutionNormOne_val_iff.mpr (funext fun i ↦ mem_involutionNormOne_val_iff.mp (f i).2)⟩
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  map_mul' _ _ := by ext i; rfl

/-- The swap ring involution `(x, y) ↦ (y, x)` on `L × L`. -/
@[expose] def swapRingEquiv (L : Type*) [CommRing L] : L × L ≃+* L × L := RingEquiv.prodComm

@[simp] theorem swapRingEquiv_apply (L : Type*) [CommRing L] (p : L × L) :
    swapRingEquiv L p = (p.2, p.1) := by rfl

theorem swapRingEquiv_involutive (L : Type*) [CommRing L] :
    Function.Involutive (swapRingEquiv L) := fun ⟨_, _⟩ ↦ rfl

/-- Hyperbolic / swap-involution norm-1 isomorphism `involutionNormOne (swapRingEquiv L) ≃* Lˣ`. -/
def involutionNormOneSwapEquiv (L : Type*) [CommRing L] :
    involutionNormOne (swapRingEquiv L) ≃* Lˣ where
  toFun u := (MulEquiv.prodUnits u.1).1
  invFun x := ⟨MulEquiv.prodUnits.symm (x, x⁻¹),
    mem_involutionNormOne_val_iff.mpr (Prod.ext (Units.inv_mul x) (Units.mul_inv x))⟩
  left_inv u := by
    have h1 : (u.1 : L × L).2 * (u.1 : L × L).1 = 1 :=
      congrArg Prod.fst (mem_involutionNormOne_val_iff.mp u.2)
    have hinv : (((MulEquiv.prodUnits u.1).1)⁻¹ : Lˣ) * (u.1 : L × L).1 = 1 :=
      Units.inv_mul (MulEquiv.prodUnits u.1).1
    ext
    · rfl
    · change (((MulEquiv.prodUnits u.1).1)⁻¹ : Lˣ) = (u.1 : L × L).2
      calc (((MulEquiv.prodUnits u.1).1)⁻¹ : Lˣ)
          = (((MulEquiv.prodUnits u.1).1)⁻¹ : Lˣ) * ((u.1 : L × L).1 * (u.1 : L × L).2) := by
            rw [mul_comm (u.1 : L × L).1, h1, mul_one]
        _ = (u.1 : L × L).2 := by rw [← mul_assoc, hinv, one_mul]
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem coe_involutionNormOneSwapEquiv_apply (L : Type*) [CommRing L]
    (u : involutionNormOne (swapRingEquiv L)) :
    (involutionNormOneSwapEquiv L u : L) = (u.1 : L × L).1 := by rfl

/-- Induced involution on `(∀ i, E i) × (∀ j, L j × L j)`. -/
@[expose] def productAlgebraInvolution {I J : Type*} {E : I → Type*} {L : J → Type*}
    [∀ i, CommRing (E i)] [∀ j, CommRing (L j)] (τ : ∀ i, E i ≃+* E i) :
    ((∀ i, E i) × (∀ j, L j × L j)) ≃+* ((∀ i, E i) × (∀ j, L j × L j)) :=
  RingEquiv.prodCongr (piRingEquiv τ) (piRingEquiv fun j ↦ swapRingEquiv (L j))

theorem productAlgebraInvolution_involutive {I J : Type*} {E : I → Type*} {L : J → Type*}
    [∀ i, CommRing (E i)] [∀ j, CommRing (L j)] {τ : ∀ i, E i ≃+* E i}
    (hτ : ∀ i, Function.Involutive (τ i)) :
    Function.Involutive (productAlgebraInvolution (L := L) τ) := fun ⟨f, g⟩ ↦
  Prod.ext (funext fun i ↦ hτ i (f i)) (funext fun j ↦ swapRingEquiv_involutive (L j) (g j))

/-- **Product-algebra norm-1 decomposition**. -/
def unitaryProductAlgebraEquiv {I J : Type*} {E : I → Type*} {L : J → Type*}
    [∀ i, CommRing (E i)] [∀ j, CommRing (L j)] (τ : ∀ i, E i ≃+* E i) :
    involutionNormOne (productAlgebraInvolution (L := L) τ) ≃*
      (∀ i : I, involutionNormOne (τ i)) × (∀ j : J, (L j)ˣ) :=
  (involutionNormOneProdEquiv (piRingEquiv τ) (piRingEquiv fun j ↦ swapRingEquiv (L j))).trans
    (MulEquiv.prodCongr (involutionNormOnePiEquiv τ)
      ((involutionNormOnePiEquiv fun j ↦ swapRingEquiv (L j)).trans
        (MulEquiv.piCongrRight fun j ↦ involutionNormOneSwapEquiv (L j))))

section OrbitDecomposition
variable {K : Type*} {ι : Equiv.Perm K}

/-- Setoid on `{k : K // ι k ≠ k}` identifying `k` with `ι k`. -/
def twoOrbitSetoid (hι : Function.Involutive ι) : Setoid {k : K // ι k ≠ k} where
  r a b := a.1 = b.1 ∨ a.1 = ι b.1
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, hι])),
    fun h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        [exact Or.inl (h1.trans h2); exact Or.inr (h1.trans h2);
         exact Or.inr (by rw [h1, h2]); exact Or.inl (by rw [h1, h2, hι])]⟩

/-- The type of 2-orbits of an involution `ι : Equiv.Perm K`. -/
abbrev TwoOrbit (hι : Function.Involutive ι) : Type _ := Quotient (twoOrbitSetoid hι)

/-- Canonical representative in `K` for a 2-orbit of `ι`. -/
noncomputable def twoOrbitRep {hι : Function.Involutive ι} (j : TwoOrbit hι) : K :=
  (Quotient.out j).1

theorem twoOrbitRep_ne {hι : Function.Involutive ι} (j : TwoOrbit hι) :
    ι (twoOrbitRep j) ≠ twoOrbitRep j := (Quotient.out j).2

private def familyCastEquiv {F : K → Type*} [∀ k, CommRing (F k)] {k₁ k₂ : K} (h : k₁ = k₂) :
    F k₁ ≃+* F k₂ := by subst h; exact RingEquiv.refl (F k₁)

/-- Induced ring involution on a fixed factor `F k` (`ι k = k`). -/
def fixedFactorInvolution {F : K → Type*} [∀ k, CommRing (F k)]
    (φ : ∀ k, F (ι k) ≃+* F k) (i : {k : K // ι k = k}) : F i.1 ≃+* F i.1 :=
  (familyCastEquiv i.2.symm).trans (φ i.1)

/-- Equivariant ring decomposition of `(∀ k, F k)` into fixed factors and 2-orbit pairs. -/
noncomputable def orbitProductRingEquiv {F : K → Type*} [∀ k, CommRing (F k)]
    (hι : Function.Involutive ι) (φ : ∀ k, F (ι k) ≃+* F k) :
    (∀ k, F k) ≃+* (∀ i : {k : K // ι k = k}, F i.1) ×
      (∀ j : TwoOrbit hι, F (twoOrbitRep j) × F (twoOrbitRep j)) := by
  classical
  let P := (∀ i : {k : K // ι k = k}, F i.1) ×
    (∀ j : TwoOrbit hι, F (twoOrbitRep j) × F (twoOrbitRep j))
  let invF : P → ∀ k, F k := fun p k ↦
    if hk : ι k = k then p.1 ⟨k, hk⟩
    else let j : TwoOrbit hι := Quotient.mk (twoOrbitSetoid hι) ⟨k, hk⟩
      if hkr : k = twoOrbitRep j then hkr ▸ (p.2 j).1
      else
        let hkr' : k = ι (twoOrbitRep j) :=
          (@Quotient.exact _ (twoOrbitSetoid hι) ⟨k, hk⟩ (Quotient.out j)
            (Quotient.out_eq j).symm).resolve_left hkr
        hkr' ▸ (φ (twoOrbitRep j)).symm (p.2 j).2
  have hrep : ∀ (p : P) (j : TwoOrbit hι), invF p (twoOrbitRep j) = (p.2 j).1 := fun p j ↦ by
    have hr := twoOrbitRep_ne j
    have hq : Quotient.mk (twoOrbitSetoid hι) ⟨twoOrbitRep j, hr⟩ = j := Quotient.out_eq j
    dsimp only [invF]
    rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_left_of_eq_true (eq_true (by rw [hq]))]
    have hc : ∀ (j₁ j₂ : TwoOrbit hι) (hq : j₁ = j₂) (h : twoOrbitRep j₂ = twoOrbitRep j₁),
        (h ▸ (p.2 j₁).1 : F (twoOrbitRep j₂)) = (p.2 j₂).1 := fun _ _ hq _ ↦ by subst hq; rfl
    exact hc _ j hq (by rw [hq])
  have hirep : ∀ (p : P) (j : TwoOrbit hι),
      invF p (ι (twoOrbitRep j)) = (φ (twoOrbitRep j)).symm (p.2 j).2 := fun p j ↦ by
    have hr := twoOrbitRep_ne j
    have hir : ι (ι (twoOrbitRep j)) ≠ ι (twoOrbitRep j) := by rw [hι]; exact hr.symm
    have hq : Quotient.mk (twoOrbitSetoid hι) ⟨ι (twoOrbitRep j), hir⟩ = j :=
      (@Quotient.sound _ (twoOrbitSetoid hι) _ ⟨twoOrbitRep j, hr⟩ (Or.inr rfl)).trans
        (Quotient.out_eq j)
    dsimp only [invF]
    rw [dite_eq_right_of_eq_false (eq_false hir),
      dite_eq_right_of_eq_false (eq_false (by rw [hq]; exact hr))]
    have hc : ∀ (j₁ j₂ : TwoOrbit hι) (hq : j₁ = j₂) (h : ι (twoOrbitRep j₂) = ι (twoOrbitRep j₁)),
        (h ▸ (φ (twoOrbitRep j₁)).symm (p.2 j₁).2 : F (ι (twoOrbitRep j₂))) =
          (φ (twoOrbitRep j₂)).symm (p.2 j₂).2 := fun _ _ hq _ ↦ by subst hq; rfl
    exact hc _ j hq (by rw [hq])
  refine
    { toFun := fun x ↦
        (fun i ↦ x i.1, fun j ↦ (x (twoOrbitRep j), φ (twoOrbitRep j) (x (ι (twoOrbitRep j)))))
      invFun := invF
      left_inv := fun x ↦ funext fun k ↦ ?_
      right_inv := fun p ↦ Prod.ext
        (funext fun i ↦ by dsimp only [invF]; rw [dite_eq_left_of_eq_true (eq_true i.2)])
        (funext fun j ↦ Prod.ext (hrep p j) (by
          change φ (twoOrbitRep j) (invF p (ι (twoOrbitRep j))) = (p.2 j).2
          rw [hirep, (φ _).apply_symm_apply]))
      map_mul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ Prod.ext rfl (map_mul _ _ _))
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ Prod.ext rfl (map_add _ _ _)) }
  by_cases hk : ι k = k
  · dsimp only [invF]; rw [dite_eq_left_of_eq_true (eq_true hk)]
  · let j : TwoOrbit hι := Quotient.mk (twoOrbitSetoid hι) ⟨k, hk⟩
    by_cases hkr : k = twoOrbitRep j
    · rw [hkr, hrep]
    · have hkr' : k = ι (twoOrbitRep j) :=
        (@Quotient.exact _ (twoOrbitSetoid hι) ⟨k, hk⟩ (Quotient.out j)
          (Quotient.out_eq j).symm).resolve_left hkr
      rw [hkr', hirep, (φ _).symm_apply_apply]

@[simp] theorem orbitProductRingEquiv_apply_fst {F : K → Type*} [∀ k, CommRing (F k)]
    (hι : Function.Involutive ι) (φ : ∀ k, F (ι k) ≃+* F k) (x : ∀ k, F k)
    (i : {k : K // ι k = k}) : (orbitProductRingEquiv hι φ x).1 i = x i.1 := by rfl

@[simp] theorem orbitProductRingEquiv_apply_snd {F : K → Type*} [∀ k, CommRing (F k)]
    (hι : Function.Involutive ι) (φ : ∀ k, F (ι k) ≃+* F k) (x : ∀ k, F k) (j : TwoOrbit hι) :
    (orbitProductRingEquiv hι φ x).2 j =
      (x (twoOrbitRep j), φ (twoOrbitRep j) (x (ι (twoOrbitRep j)))) := by rfl

/-- Canonical orbit decomposition of `involutionNormOne` for idempotent-permuting involutions. -/
noncomputable def involutionNormOneOrbitEquiv {F : K → Type*} [∀ k, CommRing (F k)]
    (hι : Function.Involutive ι) (τ : (∀ k, F k) ≃+* (∀ k, F k))
    (hτ_inv : Function.Involutive τ) (φ : ∀ k, F (ι k) ≃+* F k)
    (hτ_comp : ∀ (x : ∀ k, F k) (k : K), τ x k = φ k (x (ι k))) :
    involutionNormOne τ ≃*
      (∀ i : {k : K // ι k = k}, involutionNormOne (fixedFactorInvolution φ i)) ×
        (∀ j : TwoOrbit hι, (F (twoOrbitRep j))ˣ) :=
  (involutionNormOneCongr (orbitProductRingEquiv hι φ) fun x ↦ Prod.ext
    (funext fun i ↦ by
      rw [orbitProductRingEquiv_apply_fst]
      change τ x i.1 = fixedFactorInvolution φ i (x i.1)
      rw [hτ_comp]; dsimp only [fixedFactorInvolution, RingEquiv.trans_apply]; congr 1
      have hc : ∀ (k m : K) (hk : m = k) (y : ∀ t, F t), y m = familyCastEquiv hk.symm (y k) :=
        fun _ _ hk _ ↦ by subst hk; simp [familyCastEquiv]
      exact hc i.1 (ι i.1) i.2 x)
    (funext fun j ↦ by
      rw [orbitProductRingEquiv_apply_snd]
      change (τ x (twoOrbitRep j), φ (twoOrbitRep j) (τ x (ι (twoOrbitRep j)))) =
        (φ (twoOrbitRep j) (x (ι (twoOrbitRep j))), x (twoOrbitRep j))
      exact Prod.ext (hτ_comp x _) (by rw [← hτ_comp (τ x) _, hτ_inv x]))).trans
    (unitaryProductAlgebraEquiv (fixedFactorInvolution φ))

end OrbitDecomposition
end InvolutionNormOne

/-! #### Adjoint Involution and Regular Semisimple Centralizers in `unitaryGroup` -/

section UnitaryCentralizer
variable {E : Type*} [Field E] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) E

private theorem map_diag_tr_hom (σ : E →+* E) (d : Fin n → E) :
    ((Matrix.diagonal d).map σ)ᵀ = Matrix.diagonal (fun i ↦ σ (d i)) := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem map_diag_tr (σ : E ≃+* E) (d : Fin n → E) :
    ((Matrix.diagonal d).map σ)ᵀ = Matrix.diagonal (fun i ↦ σ (d i)) :=
  map_diag_tr_hom (σ : E →+* E) d

private theorem map_one_tr (σ : E ≃+* E) : ((1 : Mat).map σ)ᵀ = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The **Hermitian adjoint involution** `α_H(X) = H⁻¹ (σ X)ᵀ H` on `Matrix (Fin n) (Fin n) E`. -/
def hermitianAdjoint (σ : E ≃+* E) (H : GL (Fin n) E) (X : Mat) : Mat :=
  (H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1

theorem hermitianAdjoint_def (σ : E ≃+* E) (H : GL (Fin n) E) (X : Mat) :
    hermitianAdjoint σ H X = (H⁻¹ : GL (Fin n) E).1 * (X.map σ)ᵀ * H.1 := by rfl

@[simp] theorem hermitianAdjoint_one (σ : E ≃+* E) (H : GL (Fin n) E) :
    hermitianAdjoint σ H 1 = 1 := by
  rw [hermitianAdjoint_def, map_one_tr, Matrix.mul_one]; exact Units.inv_mul H

@[simp] theorem hermitianAdjoint_add (σ : E ≃+* E) (H : GL (Fin n) E) (X Y : Mat) :
    hermitianAdjoint σ H (X + Y) = hermitianAdjoint σ H X + hermitianAdjoint σ H Y := by
  have hadd : (X + Y).map σ = X.map σ + Y.map σ := by ext i j; simp
  rw [hermitianAdjoint_def, hermitianAdjoint_def, hermitianAdjoint_def, hadd,
    Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem hermitianAdjoint_mul (σ : E ≃+* E) (H : GL (Fin n) E) (X Y : Mat) :
    hermitianAdjoint σ H (X * Y) = hermitianAdjoint σ H Y * hermitianAdjoint σ H X := by
  rw [hermitianAdjoint_def, hermitianAdjoint_def, hermitianAdjoint_def, Matrix.map_mul,
    Matrix.transpose_mul]
  calc (H⁻¹ : GL (Fin n) E).1 * ((Y.map σ)ᵀ * (X.map σ)ᵀ) * H.1
      = (H⁻¹ : GL (Fin n) E).1 * (Y.map σ)ᵀ * (H.1 * (H⁻¹ : GL (Fin n) E).1) * (X.map σ)ᵀ * H.1 :=
        by rw [show H.1 * (H⁻¹ : GL (Fin n) E).1 = 1 from Units.mul_inv H, Matrix.mul_one]
           simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

@[simp] theorem hermitianAdjoint_smul (σ : E ≃+* E) (H : GL (Fin n) E) (c : E) (X : Mat) :
    hermitianAdjoint σ H (c • X) = σ c • hermitianAdjoint σ H X := by
  have hsm : (c • X).map σ = σ c • X.map σ := by ext i j; simp [map_mul]
  rw [hermitianAdjoint_def, hermitianAdjoint_def, hsm, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul]

theorem hermitianAdjoint_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : GL (Fin n) E} (hH : (H.1.map σ)ᵀ = H.1) : Function.Involutive (hermitianAdjoint σ H) := by
  intro X
  have hinvH : (H⁻¹ : GL (Fin n) E).1 * H.1 = 1 := Units.inv_mul H
  have hH_inv : ((H⁻¹ : GL (Fin n) E).1.map σ)ᵀ = (H⁻¹ : GL (Fin n) E).1 := by
    have hmul : H.1 * ((H⁻¹ : GL (Fin n) E).1.map σ)ᵀ = 1 := by
      rw [← hH, ← Matrix.transpose_mul, ← Matrix.map_mul, hinvH, map_one_tr]
    calc ((H⁻¹ : GL (Fin n) E).1.map σ)ᵀ = (H⁻¹ : GL (Fin n) E).1 * (H.1 * _) := by
          rw [← Matrix.mul_assoc, hinvH, Matrix.one_mul]
      _ = _ := by rw [hmul, Matrix.mul_one]
  have hXX : (((X.map σ)ᵀ).map σ)ᵀ = X := by ext i j; exact hσ (X i j)
  rw [hermitianAdjoint_def, hermitianAdjoint_def, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, hH, hH_inv, hXX]
  simp only [Matrix.mul_assoc]
  rw [hinvH, Matrix.mul_one, ← Matrix.mul_assoc _ H.1, hinvH, Matrix.one_mul]

/-- Membership in `unitaryGroup σ H.1` is equivalent to `α_H(g) = g⁻¹`. -/
theorem mem_unitaryGroup_iff_hermitianAdjoint (σ : E ≃+* E) (H : GL (Fin n) E)
    (g : GL (Fin n) E) :
    g ∈ unitaryGroup (σ : E →+* E) H.1 ↔ hermitianAdjoint σ H g.1 = (g⁻¹ : GL (Fin n) E).1 := by
  rw [mem_unitaryGroup_iff, hermitianAdjoint_def]; change (g.1.map σ)ᵀ * H.1 * g.1 = H.1 ↔ _
  constructor <;> intro hg
  · calc (H⁻¹ : GL (Fin n) E).1 * (g.1.map σ)ᵀ * H.1
        = (H⁻¹ : GL (Fin n) E).1 * ((g.1.map σ)ᵀ * H.1 * g.1) * (g⁻¹ : GL (Fin n) E).1 := by
          simp only [Matrix.mul_assoc, show g.1 * (g⁻¹ : GL (Fin n) E).1 = 1 from Units.mul_inv g,
            Matrix.mul_one]
      _ = _ := by rw [hg, show (H⁻¹ : GL (Fin n) E).1 * H.1 = 1 from Units.inv_mul H,
            Matrix.one_mul]
  · calc (g.1.map σ)ᵀ * H.1 * g.1
        = H.1 * ((H⁻¹ : GL (Fin n) E).1 * (g.1.map σ)ᵀ * H.1) * g.1 := by
          simp only [← Matrix.mul_assoc, show H.1 * (H⁻¹ : GL (Fin n) E).1 = 1 from Units.mul_inv H,
            Matrix.one_mul]
      _ = _ := by rw [hg, Matrix.mul_assoc,
            show (g⁻¹ : GL (Fin n) E).1 * g.1 = 1 from Units.inv_mul g, Matrix.mul_one]

/-- The centralizer subgroup of `γ` inside `unitaryGroup σ H`. -/
def unitaryCentralizer (σ : E →+* E) (H : Mat) (γ : unitaryGroup σ H) :
    Subgroup (unitaryGroup σ H) := Subgroup.centralizer {γ}

theorem unitaryCentralizer_def (σ : E →+* E) (H : Mat) (γ : unitaryGroup σ H) :
    unitaryCentralizer σ H γ = Subgroup.centralizer {γ} := by rfl

@[simp] theorem mem_unitaryCentralizer_iff {σ : E →+* E} {H : Mat} {γ g : unitaryGroup σ H} :
    g ∈ unitaryCentralizer σ H γ ↔ g * γ = γ * g := by
  rw [unitaryCentralizer_def, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]; exact eq_comm

/-- **Cyclic-vector centralizer theorem**: every matrix commuting with `γ` lies in `E[γ]`. -/
theorem mem_adjoin_of_commute_of_cyclic (γ : Mat) (v : Fin n → E)
    (hcyc : Submodule.span E (Set.range fun k : Fin n ↦ (γ ^ (k : ℕ)) *ᵥ v) = ⊤)
    {X : Mat} (hcomm : X * γ = γ * X) : X ∈ Algebra.adjoin E ({γ} : Set Mat) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
    (show X *ᵥ v ∈ _ by rw [hcyc]; trivial)
  let P : Mat := ∑ k : Fin n, c k • (γ ^ (k : ℕ))
  have hP_mem : P ∈ Algebra.adjoin E ({γ} : Set Mat) := Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _) (c k)
  have hPv : P *ᵥ v = X *ᵥ v := by simp only [P, Matrix.sum_mulVec, Matrix.smul_mulVec]; exact hc
  have hcs : Commute (X - P) γ := (show Commute X γ from hcomm).sub_left (by
    change P * γ = γ * P
    simp only [P, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (c k • ·) (Commute.pow_self γ (k : ℕ)))
  have hXeq : X = P := sub_eq_zero.mp (Matrix.toLin'.injective (LinearMap.ext fun w ↦ by
    rw [Matrix.toLin'_apply, map_zero]
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
      (show w ∈ _ by rw [hcyc]; trivial)
    rw [Matrix.mulVec_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcs.pow_right (k : ℕ), ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, hPv, sub_self, Matrix.mulVec_zero, smul_zero]))
  rwa [hXeq]

/-- Any diagonal matrix with distinct entries has cyclic vector `fun _ ↦ 1` (Vandermonde). -/
theorem exists_cyclic_of_diagonal_injective {u : Fin n → E} (hu : Function.Injective u) :
    Submodule.span E
      (Set.range fun k : Fin n ↦ (Matrix.diagonal u ^ (k : ℕ)) *ᵥ (fun _ ↦ (1 : E))) = ⊤ := by
  have hunit : IsUnit (Matrix.vandermonde u) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (Matrix.det_vandermonde_ne_zero_iff.mpr hu))
  rw [eq_top_iff]; intro w _; rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨(hunit.unit⁻¹ : GL (Fin n) E).1 *ᵥ w, ?_⟩
  have hmul : Matrix.vandermonde u *ᵥ ((hunit.unit⁻¹ : GL (Fin n) E).1 *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec,
      show Matrix.vandermonde u * (hunit.unit⁻¹ : GL (Fin n) E).1 = 1 from Units.mul_inv hunit.unit,
      Matrix.one_mulVec]
  ext i; have hi := congrFun hmul i; rw [Matrix.mulVec, dotProduct] at hi; rw [← hi]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply,
    Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- By Cayley–Hamilton, `γ⁻¹ ∈ Algebra.adjoin E {γ}` for any `γ : GL (Fin n) E`. -/
theorem inv_mem_adjoin_singleton (γ : GL (Fin n) E) :
    (γ⁻¹ : GL (Fin n) E).1 ∈ Algebra.adjoin E ({γ.1} : Set Mat) := by
  let p := γ.1.charpoly
  have hc0_ne : p.coeff 0 ≠ 0 := fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det γ.1).mp γ.isUnit).ne_zero
      (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])
  have haeval : γ.1 * Polynomial.aeval γ.1 p.divX + (p.coeff 0) • (1 : Mat) = 0 := by
    have h := congrArg (Polynomial.aeval γ.1) (Polynomial.X_mul_divX_add p)
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h
    dsimp [p] at h; rw [Matrix.aeval_self_charpoly] at h; exact h
  have h1 : γ.1 * (-(p.coeff 0)⁻¹ • Polynomial.aeval γ.1 p.divX) = 1 := by
    rw [Matrix.mul_smul, eq_neg_of_add_eq_zero_left haeval, smul_neg, smul_smul, neg_mul, neg_smul,
      neg_neg, inv_mul_cancel₀ hc0_ne, one_smul]
  have hmul : (γ⁻¹ : GL (Fin n) E).1 = (-(p.coeff 0)⁻¹) • Polynomial.aeval γ.1 p.divX := by
    calc (γ⁻¹ : GL (Fin n) E).1 = ((γ⁻¹ : GL (Fin n) E).1 * γ.1) * _ := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = _ := by rw [show (γ⁻¹ : GL (Fin n) E).1 * γ.1 = 1 from Units.inv_mul γ, Matrix.one_mul]
  rw [hmul]
  exact Subalgebra.smul_mem _
    (Algebra.adjoin_singleton_eq_range_aeval E γ.1 |>.symm ▸ ⟨p.divX, rfl⟩) _

/-- Commutative `E`-subalgebra `E[γ] = Algebra.adjoin E {γ}` generated by a single matrix `γ`. -/
structure AdjoinMatrix (γ : Mat) where
  /-- The underlying matrix. -/
  val : Mat
  /-- Membership in `Algebra.adjoin E {γ}`. -/
  mem : val ∈ Algebra.adjoin E ({γ} : Set Mat)
namespace AdjoinMatrix
@[ext] theorem ext {γ : Mat} {a b : AdjoinMatrix γ} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

theorem commute_of_mem_adjoin {γ X Y : Mat} (hX : X ∈ Algebra.adjoin E ({γ} : Set Mat))
    (hY : Y ∈ Algebra.adjoin E ({γ} : Set Mat)) : X * Y = Y * X := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hX hY
  obtain ⟨p, rfl⟩ := hX; obtain ⟨q, rfl⟩ := hY; rw [← map_mul, mul_comm, map_mul]

instance instCommRing (γ : Mat) : CommRing (AdjoinMatrix γ) where
  zero := ⟨0, Subalgebra.zero_mem _⟩
  one := ⟨1, Subalgebra.one_mem _⟩
  add a b := ⟨a.val + b.val, Subalgebra.add_mem _ a.mem b.mem⟩
  neg a := ⟨-a.val, Subalgebra.neg_mem _ a.mem⟩
  sub a b := ⟨a.val - b.val, Subalgebra.sub_mem _ a.mem b.mem⟩
  mul a b := ⟨a.val * b.val, Subalgebra.mul_mem _ a.mem b.mem⟩
  nsmul n a := ⟨n • a.val, Subalgebra.nsmul_mem _ a.mem n⟩
  zsmul n a := ⟨n • a.val, Subalgebra.zsmul_mem _ a.mem n⟩
  npow n a := ⟨a.val ^ n, Subalgebra.pow_mem _ a.mem n⟩
  natCast n := ⟨n, Subalgebra.natCast_mem _ n⟩
  intCast n := ⟨n, Subalgebra.intCast_mem _ n⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)
  mul_comm a b := ext (commute_of_mem_adjoin a.mem b.mem)
end AdjoinMatrix

/-- **Involution stability of `E[γ]`**: `hermitianAdjoint σ H` preserves `E[γ]`. -/
theorem hermitianAdjoint_mem_adjoin {σ : E ≃+* E} (H : GL (Fin n) E)
    (γ : unitaryGroup (σ : E →+* E) H.1) {X : Mat} (hX : X ∈ Algebra.adjoin E ({γ.1.1} : Set Mat)) :
    hermitianAdjoint σ H X ∈ Algebra.adjoin E ({γ.1.1} : Set Mat) := by
  have hγ_adj := (mem_unitaryGroup_iff_hermitianAdjoint σ H γ.1).mp γ.2
  have hγ_inv := inv_mem_adjoin_singleton γ.1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hX; obtain ⟨p, rfl⟩ := hX
  change hermitianAdjoint σ H (Polynomial.aeval γ.1.1 p) ∈ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hermitianAdjoint_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k a =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, hermitianAdjoint_smul]; refine Subalgebra.smul_mem _ ?_ (σ a)
      induction k with
      | zero => simp only [pow_zero, hermitianAdjoint_one]; exact Subalgebra.one_mem _
      | succ k ih =>
          rw [pow_succ, hermitianAdjoint_mul, hγ_adj]
          exact Subalgebra.mul_mem _ hγ_inv ih

/-- The restricted ring involution `α_H` on `AdjoinMatrix γ.1.1`. -/
def adjoinHermitianInvolution (σ : E ≃+* E) (hσ : Function.Involutive σ) (H : GL (Fin n) E)
    (hH : (H.1.map σ)ᵀ = H.1) (γ : unitaryGroup (σ : E →+* E) H.1) :
    AdjoinMatrix γ.1.1 ≃+* AdjoinMatrix γ.1.1 where
  toFun a := ⟨hermitianAdjoint σ H a.val, hermitianAdjoint_mem_adjoin H γ a.mem⟩
  invFun a := ⟨hermitianAdjoint σ H a.val, hermitianAdjoint_mem_adjoin H γ a.mem⟩
  left_inv a := AdjoinMatrix.ext (hermitianAdjoint_involutive hσ hH a.val)
  right_inv a := AdjoinMatrix.ext (hermitianAdjoint_involutive hσ hH a.val)
  map_mul' a b := AdjoinMatrix.ext (by
    change hermitianAdjoint σ H (a.val * b.val) = _; rw [hermitianAdjoint_mul]
    exact AdjoinMatrix.commute_of_mem_adjoin (hermitianAdjoint_mem_adjoin H γ b.mem)
      (hermitianAdjoint_mem_adjoin H γ a.mem))
  map_add' a b := AdjoinMatrix.ext (hermitianAdjoint_add σ H a.val b.val)

/-- **Centralizer Structure Theorem**: for `γ ∈ U(σ, H)` with a cyclic vector,
`unitaryCentralizer σ H.1 γ ≃* involutionNormOne (adjoinHermitianInvolution σ hσ H hH γ)`. -/
def unitaryCentralizerEquivInvolutionNormOne (σ : E ≃+* E) (hσ : Function.Involutive σ)
    (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1) (γ : unitaryGroup (σ : E →+* E) H.1)
    (v : Fin n → E)
    (hcyc : Submodule.span E (Set.range fun k : Fin n ↦ (γ.1.1 ^ (k : ℕ)) *ᵥ v) = ⊤) :
    unitaryCentralizer (σ : E →+* E) H.1 γ ≃*
      involutionNormOne (adjoinHermitianInvolution σ hσ H hH γ) where
  toFun g := by
    have hg := mem_unitaryCentralizer_iff.mp g.2
    have hmem := mem_adjoin_of_commute_of_cyclic γ.1.1 v hcyc
      (congrArg (fun x : unitaryGroup (σ : E →+* E) H.1 ↦ x.1.1) hg)
    have hmem_inv := mem_adjoin_of_commute_of_cyclic γ.1.1 v hcyc
      (congrArg (fun x : unitaryGroup (σ : E →+* E) H.1 ↦ x.1.1)
        (show g.1⁻¹ * γ = γ * g.1⁻¹ by
          calc g.1⁻¹ * γ = g.1⁻¹ * (γ * g.1) * g.1⁻¹ := by group
            _ = g.1⁻¹ * (g.1 * γ) * g.1⁻¹ := by rw [hg]
            _ = γ * g.1⁻¹ := by group))
    refine ⟨⟨⟨g.1.1.1, hmem⟩, ⟨(g.1.1⁻¹ : GL (Fin n) E).1, hmem_inv⟩,
      AdjoinMatrix.ext (Units.mul_inv g.1.1), AdjoinMatrix.ext (Units.inv_mul g.1.1)⟩, ?_⟩
    rw [mem_involutionNormOne_val_iff]; apply AdjoinMatrix.ext
    change hermitianAdjoint σ H g.1.1.1 * g.1.1.1 = 1
    rw [(mem_unitaryGroup_iff_hermitianAdjoint σ H g.1.1).mp g.1.2]; exact Units.inv_mul g.1.1
  invFun u := by
    let gGL : GL (Fin n) E :=
      ⟨(u.1 : AdjoinMatrix γ.1.1).val, ((u.1⁻¹ : (AdjoinMatrix γ.1.1)ˣ) : AdjoinMatrix γ.1.1).val,
        congrArg AdjoinMatrix.val (Units.mul_inv u.1),
        congrArg AdjoinMatrix.val (Units.inv_mul u.1)⟩
    have hgU : gGL ∈ unitaryGroup (σ : E →+* E) H.1 := by
      rw [mem_unitaryGroup_iff_hermitianAdjoint]
      have hnorm : hermitianAdjoint σ H gGL.1 * gGL.1 = 1 :=
        congrArg AdjoinMatrix.val (mem_involutionNormOne_val_iff.mp u.2)
      calc hermitianAdjoint σ H gGL.1
          = (hermitianAdjoint σ H gGL.1 * gGL.1) * (gGL⁻¹ : GL (Fin n) E).1 := by
            rw [Matrix.mul_assoc, show gGL.1 * (gGL⁻¹ : GL (Fin n) E).1 = 1 from Units.mul_inv gGL,
              Matrix.mul_one]
        _ = (gGL⁻¹ : GL (Fin n) E).1 := by rw [hnorm, Matrix.one_mul]
    exact ⟨⟨gGL, hgU⟩, mem_unitaryCentralizer_iff.mpr (Subtype.ext (Units.ext
      (AdjoinMatrix.commute_of_mem_adjoin (u.1 : AdjoinMatrix γ.1.1).mem
        (Algebra.subset_adjoin rfl))))⟩
  left_inv _ := Subtype.ext (Subtype.ext (Units.ext rfl))
  right_inv _ := Subtype.ext (Units.ext (AdjoinMatrix.ext rfl))
  map_mul' _ _ := Subtype.ext (Units.ext (AdjoinMatrix.ext rfl))

/-- Product-algebra decomposition of `unitaryCentralizer σ H.1 γ`. -/
def unitaryCentralizerEquivProductAlgebra {I J : Type*} {Ei : I → Type*} {Lj : J → Type*}
    [∀ i, CommRing (Ei i)] [∀ j, CommRing (Lj j)] (τ : ∀ i, Ei i ≃+* Ei i)
    (σ : E ≃+* E) (hσ : Function.Involutive σ) (H : GL (Fin n) E) (hH : (H.1.map σ)ᵀ = H.1)
    (γ : unitaryGroup (σ : E →+* E) H.1) (v : Fin n → E)
    (hcyc : Submodule.span E (Set.range fun k : Fin n ↦ (γ.1.1 ^ (k : ℕ)) *ᵥ v) = ⊤)
    (e : AdjoinMatrix γ.1.1 ≃+* (∀ i, Ei i) × (∀ j, Lj j × Lj j))
    (he : ∀ x, e (adjoinHermitianInvolution σ hσ H hH γ x) =
      productAlgebraInvolution (L := Lj) τ (e x)) :
    unitaryCentralizer (σ : E →+* E) H.1 γ ≃*
      (∀ i : I, involutionNormOne (τ i)) × (∀ j : J, (Lj j)ˣ) :=
  (unitaryCentralizerEquivInvolutionNormOne σ hσ H hH γ v hcyc).trans
    ((involutionNormOneCongr e he).trans (unitaryProductAlgebraEquiv (L := Lj) τ))

/-- Invertible diagonal matrix in `GL (Fin n) E` from nonzero entries. -/
@[expose] def diagonalGL (d : Fin n → E) (hd : ∀ i, d i ≠ 0) : GL (Fin n) E where
  val := Matrix.diagonal d; inv := Matrix.diagonal fun i ↦ (d i)⁻¹
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
                · subst h; simp [mul_inv_cancel₀ (hd i)]
                · simp [h]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
                · subst h; simp [inv_mul_cancel₀ (hd i)]
                · simp [h]

@[simp] theorem coe_diagonalGL (d : Fin n → E) (hd : ∀ i, d i ≠ 0) :
    (diagonalGL d hd : Mat) = Matrix.diagonal d := by rfl

theorem coe_diagonalGL_inv (d : Fin n → E) (hd : ∀ i, d i ≠ 0) :
    ((diagonalGL d hd)⁻¹ : GL (Fin n) E).1 = Matrix.diagonal fun i ↦ (d i)⁻¹ := by rfl

theorem diagonalGL_hermitian (σ : E ≃+* E) (h : Fin n → E) (hh_ne : ∀ i, h i ≠ 0)
    (hh_fix : ∀ i, σ (h i) = h i) : ((diagonalGL h hh_ne).1.map σ)ᵀ = (diagonalGL h hh_ne).1 := by
  rw [coe_diagonalGL, map_diag_tr]; congr 1; exact funext hh_fix

theorem diagonalGL_mem_unitaryGroup (σ : E ≃+* E) (h : Fin n → E) (u : Fin n → E)
    (hu_ne : ∀ i, u i ≠ 0) (hu_norm : ∀ i, σ (u i) * u i = 1) :
    diagonalGL u hu_ne ∈ unitaryGroup (σ : E →+* E) (Matrix.diagonal h) := by
  rw [mem_unitaryGroup_iff, coe_diagonalGL, map_diag_tr_hom, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; change σ (u i) * h i * u i = h i
  calc σ (u i) * h i * u i = (σ (u i) * u i) * h i := by ring
    _ = h i := by rw [hu_norm i, one_mul]

/-- **Diagonal Regular Unitary Centralizer Theorem**. -/
def diagonalUnitaryCentralizerEquiv (σ : E ≃+* E) (h : Fin n → E) (hh_ne : ∀ i, h i ≠ 0)
    (u : Fin n → E) (hu_inj : Function.Injective u) (hu_norm : ∀ i, σ (u i) * u i = 1) :
    let hu_ne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
      have := hu_norm i; rw [h0, mul_zero] at this; exact zero_ne_one this
    let γ : unitaryGroup (σ : E →+* E) (Matrix.diagonal h) :=
      ⟨diagonalGL u hu_ne, diagonalGL_mem_unitaryGroup σ h u hu_ne hu_norm⟩
    unitaryCentralizer (σ : E →+* E) (Matrix.diagonal h) γ ≃* (Fin n → involutionNormOne σ) := by
  intro hu_ne γ
  have hdiag_eq : ∀ g : unitaryCentralizer (σ : E →+* E) (Matrix.diagonal h) γ,
      g.1.1.1 = Matrix.diagonal (fun i ↦ g.1.1.1 i i) := fun g ↦ by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      have hcomm := congrArg (fun x : unitaryGroup (σ : E →+* E) (Matrix.diagonal h) ↦
        x.1.1 i j) (mem_unitaryCentralizer_iff.mp g.2)
      change (g.1.1.1 * Matrix.diagonal u) i j = (Matrix.diagonal u * g.1.1.1) i j at hcomm
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
      exact (mul_eq_zero.mp (show g.1.1.1 i j * (u j - u i) = 0 by
        linear_combination hcomm)).resolve_right (sub_ne_zero.mpr fun heq ↦ hij (hu_inj heq).symm)
  have hdiag_ne : ∀ g : unitaryCentralizer (σ : E →+* E) (Matrix.diagonal h) γ,
      ∀ i, g.1.1.1 i i ≠ 0 := fun g i h0 ↦ by
    have hmul := congrArg (fun M : Mat ↦ M i i) (Units.mul_inv g.1.1)
    rw [hdiag_eq g, Matrix.diagonal_mul, h0, zero_mul, Matrix.one_apply_eq] at hmul
    exact zero_ne_one hmul
  have hdiag_norm : ∀ g : unitaryCentralizer (σ : E →+* E) (Matrix.diagonal h) γ,
      ∀ i, σ (g.1.1.1 i i) * g.1.1.1 i i = 1 := fun g i ↦ by
    have hu := mem_unitaryGroup_iff.mp g.1.2
    rw [hdiag_eq g, map_diag_tr_hom, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal] at hu
    have hi := congrArg (fun M : Mat ↦ M i i) hu
    simp only [Matrix.diagonal_apply_eq, RingEquiv.coe_toRingHom] at hi
    exact mul_right_cancel₀ (hh_ne i) (by rw [one_mul]; linear_combination hi)
  exact
    { toFun := fun g i ↦ ⟨Units.mk0 (g.1.1.1 i i) (hdiag_ne g i),
        mem_involutionNormOne_val_iff.mpr (hdiag_norm g i)⟩
      invFun := fun f ↦
        ⟨⟨diagonalGL (fun i ↦ ((f i).1 : E)) (fun i ↦ (f i).1.ne_zero),
          diagonalGL_mem_unitaryGroup σ h _ (fun i ↦ (f i).1.ne_zero)
            (fun i ↦ mem_involutionNormOne_val_iff.mp (f i).2)⟩,
          mem_unitaryCentralizer_iff.mpr (Subtype.ext (Units.ext (by
            change Matrix.diagonal (fun i ↦ ((f i).1 : E)) * Matrix.diagonal u =
              Matrix.diagonal u * Matrix.diagonal (fun i ↦ ((f i).1 : E))
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; funext i; exact mul_comm _ _)))⟩
      left_inv := fun g ↦ Subtype.ext (Subtype.ext (Units.ext (hdiag_eq g).symm))
      right_inv := fun _ ↦ by ext i; simp
      map_mul' := fun g₁ g₂ ↦ by
        ext i; change (g₁.1.1.1 * g₂.1.1.1) i i = g₁.1.1.1 i i * g₂.1.1.1 i i
        rw [hdiag_eq g₁, Matrix.diagonal_mul, Matrix.diagonal_apply_eq] }

end UnitaryCentralizer


end PaperLib.UnitaryEndoscopy
end
