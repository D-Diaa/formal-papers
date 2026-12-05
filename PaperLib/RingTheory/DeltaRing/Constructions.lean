module

public import PaperLib.AlgebraicGeometry.Prismatization.DeltaRing

/-!
# Categorical and Ring-Theoretic Constructions on `δ`-Rings

Transport of `δ`-ring structures along ring equivalences, binary and arbitrary products of
`δ`-rings, `δ`-ring structures on commutative `ℚ`-algebras and on `ℚ`, `δ`-subrings, `δ`-ideals
(including `δ`-ideal generation), quotient `δ`-rings, and the first isomorphism theorem for
`δ`-rings.

## Main declarations
* `DeltaRing.transport`, `DeltaRing.transport_def`,
  `DeltaRing.map_delta_ringEquiv_iff_eq_transport`, `DeltaRingEquiv.ofTransport`,
  `DeltaRingEquiv.exists_toRingEquiv_eq_iff_eq_transport`: transport of `DeltaRing p` along
  `A ≃+* B` and characterization of `δ`-ring equivalences.
* `DeltaRing.instProd`, `DeltaRingHom.fst`, `DeltaRingHom.snd`, `DeltaRingHom.prod`,
  `DeltaRingHom.prodEquiv`: binary products of `δ`-rings and their universal property.
* `DeltaRing.instPi`, `DeltaRingHom.proj`, `DeltaRingHom.pi`, `DeltaRingHom.piEquiv`: indexed
  products of `δ`-rings and their universal property.
* `DeltaRing.ofRatAlgebraEnd`, `DeltaRing.equivRatAlgebraEnd`, `DeltaRing.instRat`,
  `DeltaRing.instUniqueRat`, `DeltaRingHom.intCastRat`, `DeltaRingHom.intCastRat_injective`:
  classification of `δ`-ring structures on `ℚ`-algebras by ring endomorphisms, unique `δ`-ring
  structure on `ℚ`, and injective canonical morphism `ℤ →δ[p] ℚ`.
* `Subring.IsDeltaSubring`, `Subring.instDeltaRing`, `Subring.eq_instDeltaRing`,
  `Subring.subtypeDeltaRingHom`: `δ`-subrings, lattice and morphism closures, and unique induced
  subring `δ`-structures.
* `Ideal.IsDeltaIdeal`, `Ideal.isDeltaIdeal_sInf`, `Ideal.deltaIdealSpan`,
  `Ideal.instIsDeltaIdealSpan`, `Ideal.deltaIdealSpan_le_iff`, `Ideal.Quotient.instDeltaRing`,
  `Ideal.Quotient.eq_instDeltaRing`, `Ideal.Quotient.mkDeltaRingHom`,
  `Ideal.Quotient.liftDeltaRingHom`, `Ideal.Quotient.liftDeltaRingHomEquiv`,
  `Ideal.Quotient.liftSpanDeltaRingHomEquiv`, `DeltaRingHom.quotientKerEquivRange`,
  `Ideal.not_isDeltaIdeal_span_p_int`: `δ`-ideals, closure under infima and suprema, generated
  `δ`-ideals, unique quotient `δ`-rings, universal quotient lifting, and the first isomorphism
  theorem.
-/

public section

open scoped DeltaRing

namespace DeltaRing

/-- Transport a `δ`-ring structure along a ring equivalence `e : A ≃+* B` via
`δ_B(b) = e(δ_A(e⁻¹(b)))`. -/
@[expose, instance_reducible]
def transport (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A]
    (e : A ≃+* B) : DeltaRing p B where
  delta' b := e (delta p (e.symm b))
  delta_zero' := by rw [map_zero, delta_zero, map_zero]
  delta_one' := by rw [map_one, delta_one, map_zero]
  delta_add' x y := by
    have hc := map_carry p e (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hc
    rw [map_add, delta_add, map_sub, map_add, hc]
  delta_mul' x y := by
    rw [map_mul, delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]

/-- Function-level formula for `DeltaRing.delta` on `DeltaRing.transport p e`. -/
theorem transport_def (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] (e : A ≃+* B) :
    @delta p _ B _ (transport p e) = fun b ↦ e (delta p (e.symm b)) := rfl

section TransportAPI
variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
/-- Pointwise formula for `DeltaRing.delta` on `DeltaRing.transport p e`. -/
@[simp]
theorem delta_transport [DeltaRing p A] (e : A ≃+* B) (b : B) :
    @delta p _ B _ (transport p e) b = e (delta p (e.symm b)) := rfl

/-- Pointwise formula for `frobeniusLift` on `DeltaRing.transport p e`. -/
theorem frobeniusLift_transport_apply [DeltaRing p A] (e : A ≃+* B) (b : B) :
    @frobeniusLift p _ B _ (transport p e) b = e (frobeniusLift p (e.symm b)) := by
  have h := @frobeniusLift_apply p _ B _ (transport p e) b
  have hA := frobeniusLift_apply (p := p) (e.symm b)
  rw [delta_transport] at h
  have he := congrArg e hA
  simp only [map_add, map_pow, map_mul, map_natCast, RingEquiv.apply_symm_apply] at he
  exact h.trans he.symm

/-- Ring-homomorphism formula for `frobeniusLift` on `DeltaRing.transport p e`. -/
@[simp]
theorem frobeniusLift_transport [DeltaRing p A] (e : A ≃+* B) :
    @frobeniusLift p _ B _ (transport p e) =
      e.toRingHom.comp ((frobeniusLift p).comp e.symm.toRingHom) := by
  ext b
  exact frobeniusLift_transport_apply e b

/-- Transport along the identity ring equivalence `RingEquiv.refl A` is the identity. -/
@[simp, grind =]
theorem transport_refl [inst : DeltaRing p A] : transport p (RingEquiv.refl A) = inst := by
  ext a
  rfl

/-- Transport along a composite ring equivalence equals iterated transport. -/
theorem transport_trans [DeltaRing p A] (e₁ : A ≃+* B) (e₂ : B ≃+* C) :
    @transport p _ B C _ _ (transport p e₁) e₂ = transport p (e₁.trans e₂) := by
  ext c
  rfl

/-- Transporting along `e` and then along `e.symm` recovers the original `δ`-ring structure. -/
@[simp, grind =]
theorem transport_symm [inst : DeltaRing p A] (e : A ≃+* B) :
    @transport p _ B A _ _ (transport p e) e.symm = inst := by
  rw [transport_trans, RingEquiv.self_trans_symm, transport_refl]

/-- A ring equivalence `e : A ≃+* B` between `δ`-rings intertwines `DeltaRing.delta` if and only if
the target `δ`-ring structure equals `DeltaRing.transport p e`. -/
theorem map_delta_ringEquiv_iff_eq_transport [DeltaRing p A] (instB : DeltaRing p B)
    (e : A ≃+* B) :
    (∀ a : A, e (delta p a) = @delta p _ B _ instB (e a)) ↔ instB = transport p e := by
  refine ⟨fun h ↦ ext fun b ↦ ?_, fun h a ↦ ?_⟩
  · rw [delta_transport, h (e.symm b), e.apply_symm_apply]
  · rw [h, delta_transport, e.symm_apply_apply]
end TransportAPI
end DeltaRing

namespace DeltaRingEquiv

/-- Canonical `δ`-ring equivalence `A ≃δ[p] B` upgrading `e : A ≃+* B` when `B` carries
`DeltaRing.transport p e`. -/
@[expose]
def ofTransport (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A]
    (e : A ≃+* B) : @DeltaRingEquiv p _ A B _ _ _ (DeltaRing.transport p e) :=
  let _ : DeltaRing p B := DeltaRing.transport p e
  { toRingEquiv := e
    map_delta' := fun a ↦ by
      change e (DeltaRing.delta p a) = e (DeltaRing.delta p (e.symm (e a)))
      rw [e.symm_apply_apply] }

section TransportAPI
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A]
/-- Evaluation of `DeltaRingEquiv.ofTransport p e` agrees with `e`. -/
theorem ofTransport_apply (e : A ≃+* B) (a : A) :
    let _ : DeltaRing p B := DeltaRing.transport p e
    ofTransport p e a = e a := rfl

/-- Evaluation of the inverse of `DeltaRingEquiv.ofTransport p e` agrees with `e.symm`. -/
theorem ofTransport_symm_apply (e : A ≃+* B) (b : B) :
    let _ : DeltaRing p B := DeltaRing.transport p e
    (ofTransport p e).symm b = e.symm b := rfl

/-- The underlying ring equivalence of `DeltaRingEquiv.ofTransport p e` is `e`. -/
@[simp]
theorem ofTransport_toRingEquiv (e : A ≃+* B) :
    @DeltaRingEquiv.toRingEquiv p _ A B _ _ _ (DeltaRing.transport p e) (ofTransport p e) = e :=
  rfl

/-- A ring equivalence `e : A ≃+* B` upgrades to a `δ`-ring equivalence `A ≃δ[p] B` if and only if
the target `δ`-ring structure equals `DeltaRing.transport p e`. -/
theorem exists_toRingEquiv_eq_iff_eq_transport (instB : DeltaRing p B) (e : A ≃+* B) :
    (∃ e' : @DeltaRingEquiv p _ A B _ _ _ instB, e'.toRingEquiv = e) ↔
      instB = DeltaRing.transport p e := by
  rw [← DeltaRing.map_delta_ringEquiv_iff_eq_transport instB e]
  let _ : DeltaRing p B := instB
  refine ⟨fun ⟨e', he'⟩ a ↦ ?_, fun h ↦ ⟨{ toRingEquiv := e, map_delta' := h }, rfl⟩⟩
  rw [← he', toRingEquiv_apply, toRingEquiv_apply]
  exact e'.map_delta a
end TransportAPI
end DeltaRingEquiv

namespace DeltaRing

section Prod
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]
/-- Componentwise `δ`-ring structure on a binary product `A × B` of `δ`-rings. -/
instance instProd : DeltaRing p (A × B) where
  delta' x := (delta p x.1, delta p x.2)
  delta_zero' := Prod.ext delta_zero delta_zero
  delta_one' := Prod.ext delta_one delta_one
  delta_add' x y := by
    have hc₁ := map_carry p (RingHom.fst A B) x y
    have hc₂ := map_carry p (RingHom.snd A B) x y
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, delta_add]
      exact congrArg (delta p x.1 + delta p y.1 - ·) hc₁.symm
    · rw [Prod.snd_add, delta_add]
      exact congrArg (delta p x.2 + delta p y.2 - ·) hc₂.symm
  delta_mul' x y := Prod.ext (by simp [delta_mul]) (by simp [delta_mul])

/-- First coordinate of `DeltaRing.delta p` on a binary product `A × B`. -/
@[simp, grind =]
theorem delta_prod_fst (x : A × B) : (delta p x).1 = delta p x.1 := rfl

/-- Second coordinate of `DeltaRing.delta p` on a binary product `A × B`. -/
@[simp, grind =]
theorem delta_prod_snd (x : A × B) : (delta p x).2 = delta p x.2 := rfl

/-- Evaluation of `DeltaRing.delta p` on a pair `(a, b) : A × B`. -/
@[simp, grind =]
theorem delta_prod_mk (a : A) (b : B) : delta p (a, b) = (delta p a, delta p b) := rfl

/-- Componentwise evaluation of `frobeniusLift` on `A × B`. -/
theorem frobeniusLift_prod_apply (x : A × B) :
    frobeniusLift p x = (frobeniusLift p x.1, frobeniusLift p x.2) :=
  Prod.ext (by simp [frobeniusLift_apply]) (by simp [frobeniusLift_apply])
end Prod

section Pi
variable {p : ℕ} [Fact p.Prime] {ι : Type*} {A : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)]
/-- Coordinatewise `δ`-ring structure on an indexed product `∀ i, A i` of `δ`-rings. -/
instance instPi : DeltaRing p (∀ i, A i) where
  delta' x i := delta p (x i)
  delta_zero' := funext fun _ ↦ delta_zero
  delta_one' := funext fun _ ↦ delta_one
  delta_add' x y := funext fun i ↦ by
    have hc := map_carry p (Pi.evalRingHom A i) x y
    change delta p (x i + y i) = delta p (x i) + delta p (y i) - (carry p x y) i
    rw [delta_add]
    exact congrArg (delta p (x i) + delta p (y i) - ·) hc.symm
  delta_mul' x y := funext fun i ↦ by simp [delta_mul]

/-- Coordinatewise evaluation of `DeltaRing.delta p` on an indexed product `∀ i, A i`. -/
@[simp, grind =]
theorem delta_pi_apply (x : ∀ i, A i) (i : ι) : delta p x i = delta p (x i) := rfl

/-- Coordinatewise evaluation of `frobeniusLift` on `∀ i, A i`. -/
theorem frobeniusLift_pi_apply (x : ∀ i, A i) (i : ι) :
    frobeniusLift p x i = frobeniusLift p (x i) := by
  simp [frobeniusLift_apply]
end Pi
end DeltaRing

namespace DeltaRingHom

/-- First projection `A × B →δ[p] A` as a `δ`-ring homomorphism. -/
@[expose]
def fst (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] : A × B →δ[p] A where
  toRingHom := RingHom.fst A B
  map_delta' _ := rfl

/-- Second projection `A × B →δ[p] B` as a `δ`-ring homomorphism. -/
@[expose]
def snd (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] : A × B →δ[p] B where
  toRingHom := RingHom.snd A B
  map_delta' _ := rfl

section Prod
variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
/-- Evaluation of `DeltaRingHom.fst p A B` on a pair `x : A × B`. -/
@[simp, grind =]
theorem fst_apply (x : A × B) : fst p A B x = x.1 := rfl

/-- Evaluation of `DeltaRingHom.snd p A B` on a pair `x : A × B`. -/
@[simp, grind =]
theorem snd_apply (x : A × B) : snd p A B x = x.2 := rfl

/-- Universal pairing `(f, g) : C →δ[p] A × B` of two `δ`-ring homomorphisms. -/
@[expose]
def prod (f : C →δ[p] A) (g : C →δ[p] B) : C →δ[p] A × B where
  toRingHom := f.toRingHom.prod g.toRingHom
  map_delta' c := Prod.ext (f.map_delta c) (g.map_delta c)

/-- Pointwise evaluation of the product pairing `f.prod g : C →δ[p] A × B`. -/
@[simp, grind =]
theorem prod_apply (f : C →δ[p] A) (g : C →δ[p] B) (c : C) : f.prod g c = (f c, g c) := rfl

/-- Composing `f.prod g` with the first projection recovers `f`. -/
@[simp, grind =]
theorem fst_comp_prod (f : C →δ[p] A) (g : C →δ[p] B) : (fst p A B).comp (f.prod g) = f := by
  ext c; rfl

/-- Composing `f.prod g` with the second projection recovers `g`. -/
@[simp, grind =]
theorem snd_comp_prod (f : C →δ[p] A) (g : C →δ[p] B) : (snd p A B).comp (f.prod g) = g := by
  ext c; rfl

/-- Pairing the two projections `fst` and `snd` yields the identity `δ`-ring homomorphism. -/
@[simp, grind =]
theorem prod_fst_snd : (fst p A B).prod (snd p A B) = DeltaRingHom.id p (A × B) := by
  ext x <;> rfl

/-- Universal property of binary products in the category of `δ`-rings. -/
@[expose]
def prodEquiv : (C →δ[p] A × B) ≃ (C →δ[p] A) × (C →δ[p] B) where
  toFun h := ((fst p A B).comp h, (snd p A B).comp h)
  invFun fg := fg.1.prod fg.2
  left_inv h := by ext c <;> rfl
  right_inv fg := Prod.ext (fst_comp_prod fg.1 fg.2) (snd_comp_prod fg.1 fg.2)

/-- Forward map of `DeltaRingHom.prodEquiv` composes with `fst` and `snd`. -/
@[simp, grind =]
theorem prodEquiv_apply (h : C →δ[p] A × B) :
    prodEquiv h = ((fst p A B).comp h, (snd p A B).comp h) := rfl

/-- Inverse map of `DeltaRingHom.prodEquiv` pairs two `δ`-ring homomorphisms via `prod`. -/
@[simp, grind =]
theorem prodEquiv_symm_apply (fg : (C →δ[p] A) × (C →δ[p] B)) :
    prodEquiv.symm fg = fg.1.prod fg.2 := rfl
end Prod

/-- Evaluation at `i : ι` on an indexed product `∀ j, A j` as a `δ`-ring homomorphism. -/
@[expose]
def proj (p : ℕ) [Fact p.Prime] {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, DeltaRing p (A i)] (i : ι) : (∀ j, A j) →δ[p] A i where
  toRingHom := Pi.evalRingHom A i
  map_delta' _ := rfl

section Pi
variable {p : ℕ} [Fact p.Prime] {ι : Type*} {A : ι → Type*} {C : Type*}
  [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)] [CommRing C] [DeltaRing p C]
/-- Evaluation of the coordinate projection `DeltaRingHom.proj p A i` on `x : ∀ j, A j`. -/
@[simp, grind =]
theorem proj_apply (i : ι) (x : ∀ j, A j) : proj p A i x = x i := rfl

/-- Universal fan `C →δ[p] ∀ i, A i` of an indexed family of `δ`-ring homomorphisms. -/
@[expose]
def pi (f : ∀ i, C →δ[p] A i) : C →δ[p] ∀ i, A i where
  toRingHom := RingHom.pi fun i ↦ (f i).toRingHom
  map_delta' c := funext fun i ↦ (f i).map_delta c

/-- Coordinatewise evaluation of the universal fan `DeltaRingHom.pi f`. -/
@[simp, grind =]
theorem pi_apply (f : ∀ i, C →δ[p] A i) (c : C) (i : ι) : pi f c i = f i c := rfl

/-- Composing `DeltaRingHom.pi f` with the `i`-th projection recovers `f i`. -/
@[simp, grind =]
theorem proj_comp_pi (f : ∀ i, C →δ[p] A i) (i : ι) : (proj p A i).comp (pi f) = f i := by
  ext c; rfl

/-- The universal fan of the coordinate projections `proj p A` is the identity homomorphism. -/
@[simp, grind =]
theorem pi_proj : pi (proj p A) = DeltaRingHom.id p (∀ i, A i) := by
  ext x; rfl

/-- Universal property of indexed products in the category of `δ`-rings. -/
@[expose]
def piEquiv : (C →δ[p] ∀ i, A i) ≃ (∀ i, C →δ[p] A i) where
  toFun h i := (proj p A i).comp h
  invFun f := pi f
  left_inv h := by ext c; rfl
  right_inv f := funext fun i ↦ proj_comp_pi f i

/-- Forward map of `DeltaRingHom.piEquiv` composes with each coordinate projection `proj`. -/
@[simp, grind =]
theorem piEquiv_apply (h : C →δ[p] ∀ i, A i) (i : ι) :
    piEquiv h i = (proj p A i).comp h := rfl

/-- Inverse map of `DeltaRingHom.piEquiv` assembles a family of morphisms via `pi`. -/
@[simp, grind =]
theorem piEquiv_symm_apply (f : ∀ i, C →δ[p] A i) : piEquiv.symm f = pi f := rfl
end Pi
end DeltaRingHom

namespace DeltaRing

private theorem algebraMap_rat_p_inv_mul (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra ℚ A] : algebraMap ℚ A (p : ℚ)⁻¹ * (p : A) = 1 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap ℚ A) p, ← map_mul, inv_mul_cancel₀ hp0, map_one]

/-- Every commutative `ℚ`-algebra is `p`-torsion-free. -/
theorem isSMulRegular_natCast_p_of_ratAlgebra {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra ℚ A] : IsSMulRegular A (p : A) := by
  intro x y h
  have hmul : (p : A) * x = (p : A) * y := by simpa only [smul_eq_mul] using h
  have hinv := algebraMap_rat_p_inv_mul p (A := A)
  calc
    x = 1 * x := (one_mul x).symm
    _ = algebraMap ℚ A (p : ℚ)⁻¹ * ((p : A) * x) := by rw [← mul_assoc, hinv]
    _ = algebraMap ℚ A (p : ℚ)⁻¹ * ((p : A) * y) := by rw [hmul]
    _ = 1 * y := by rw [← mul_assoc, hinv]
    _ = y := one_mul y

/-- Constructs the unique `δ`-ring structure on a commutative `ℚ`-algebra `A` with Frobenius lift
equal to an arbitrary ring endomorphism `φ : A →+* A`, via `δ(a) = p⁻¹ * (φ(a) - a ^ p)`. -/
@[expose, instance_reducible]
def ofRatAlgebraEnd (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℚ A]
    (φ : A →+* A) : DeltaRing p A :=
  ofFrobeniusLift p isSMulRegular_natCast_p_of_ratAlgebra φ
    (fun a ↦ algebraMap ℚ A (p : ℚ)⁻¹ * (φ a - a ^ p)) fun a ↦ by
      have hinv := algebraMap_rat_p_inv_mul p (A := A)
      calc
        φ a = a ^ p + 1 * (φ a - a ^ p) := by ring
        _ = a ^ p + (algebraMap ℚ A (p : ℚ)⁻¹ * (p : A)) * (φ a - a ^ p) := by rw [hinv]
        _ = a ^ p + (p : A) * (algebraMap ℚ A (p : ℚ)⁻¹ * (φ a - a ^ p)) := by ring

/-- Equivalence between `δ`-ring structures on a commutative `ℚ`-algebra `A` and ring
endomorphisms `A →+* A`. -/
@[expose]
def equivRatAlgebraEnd (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra ℚ A] :
    DeltaRing p A ≃ (A →+* A) where
  toFun inst := @frobeniusLift p _ A _ inst
  invFun φ := ofRatAlgebraEnd p φ
  left_inv _ :=
    ext_of_isSMulRegular isSMulRegular_natCast_p_of_ratAlgebra
      (frobeniusLift_ofFrobeniusLift _ _ _ _)
  right_inv φ := frobeniusLift_ofFrobeniusLift _ φ _ _

section RatAlgebraAPI
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℚ A]
/-- Pointwise formula for `DeltaRing.delta` on `DeltaRing.ofRatAlgebraEnd p φ`. -/
@[simp]
theorem delta_ofRatAlgebraEnd (φ : A →+* A) (a : A) :
    @delta p _ A _ (ofRatAlgebraEnd p φ) a = algebraMap ℚ A (p : ℚ)⁻¹ * (φ a - a ^ p) := rfl

/-- `DeltaRing.frobeniusLift` on `DeltaRing.ofRatAlgebraEnd p φ` recovers `φ`. -/
theorem frobeniusLift_ofRatAlgebraEnd (φ : A →+* A) :
    @frobeniusLift p _ A _ (ofRatAlgebraEnd p φ) = φ :=
  frobeniusLift_ofFrobeniusLift _ _ _ _

/-- Forward map of `DeltaRing.equivRatAlgebraEnd` extracts `frobeniusLift p`. -/
@[simp, grind =]
theorem equivRatAlgebraEnd_apply (inst : DeltaRing p A) :
    equivRatAlgebraEnd p A inst = @frobeniusLift p _ A _ inst := rfl

/-- Inverse map of `DeltaRing.equivRatAlgebraEnd` constructs `DeltaRing.ofRatAlgebraEnd p φ`. -/
@[simp, grind =]
theorem equivRatAlgebraEnd_symm_apply (φ : A →+* A) :
    (equivRatAlgebraEnd p A).symm φ = ofRatAlgebraEnd p φ := rfl
end RatAlgebraAPI

/-- Canonical `δ`-ring structure on `ℚ` with `frobeniusLift p = RingHom.id ℚ` and
`δ(q) = (q - q ^ p) / p`. -/
instance instRat (p : ℕ) [Fact p.Prime] : DeltaRing p ℚ :=
  ofFrobeniusLift p isSMulRegular_natCast_p_of_ratAlgebra (RingHom.id ℚ)
    (fun q ↦ (q - q ^ p) / (p : ℚ)) fun q ↦ by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [RingHom.id_apply, mul_div_cancel₀ _ hp0]
      ring

section RatAPI
variable {p : ℕ} [Fact p.Prime]
/-- Explicit formula `δ(q) = (q - q ^ p) / p` for the canonical `δ`-ring structure on `ℚ`. -/
theorem delta_rat_def (q : ℚ) : delta p q = (q - q ^ p) / (p : ℚ) := rfl

/-- The Frobenius lift of the canonical `δ`-ring structure on `ℚ` is the identity. -/
@[grind =]
theorem frobeniusLift_rat : frobeniusLift p = RingHom.id ℚ :=
  frobeniusLift_ofFrobeniusLift _ _ _ _

/-- The canonical `δ`-ring structure on `ℚ` agrees with `ofRatAlgebraEnd p (RingHom.id ℚ)`. -/
theorem instRat_eq_ofRatAlgebraEnd_id : instRat p = ofRatAlgebraEnd p (RingHom.id ℚ) :=
  ext_of_isSMulRegular isSMulRegular_natCast_p_of_ratAlgebra
    (frobeniusLift_rat.trans (frobeniusLift_ofRatAlgebraEnd (RingHom.id ℚ)).symm)

end RatAPI

/-- `DeltaRing.instRat p` is the unique `δ`-ring structure on `ℚ` at `p`. -/
instance instUniqueRat (p : ℕ) [Fact p.Prime] : Unique (DeltaRing p ℚ) where
  default := instRat p
  uniq inst :=
    (equivRatAlgebraEnd p ℚ).injective
      (RingHom.ext_rat (equivRatAlgebraEnd p ℚ inst) (equivRatAlgebraEnd p ℚ (instRat p)))
end DeltaRing

namespace DeltaRingHom

/-- Canonical `δ`-ring homomorphism `ℤ →δ[p] ℚ` lifting `Int.castRingHom ℚ`. -/
@[expose]
def intCastRat (p : ℕ) [Fact p.Prime] : ℤ →δ[p] ℚ where
  toRingHom := Int.castRingHom ℚ
  map_delta' n := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hsub := DeltaRing.frobeniusLift_sub_pow (p := p) n
    rw [DeltaRing.frobeniusLift_int, RingHom.id_apply] at hsub
    have hcast := congrArg (Int.cast (R := ℚ)) hsub
    push_cast at hcast
    change ((Int.castRingHom ℚ) (DeltaRing.delta p n) : ℚ) =
      DeltaRing.delta p ((Int.castRingHom ℚ) n)
    rw [eq_intCast, eq_intCast, DeltaRing.delta_rat_def, hcast, mul_div_cancel_left₀ _ hp0]

/-- Coercion of `DeltaRingHom.intCastRat p` to a function is `Int.cast`. -/
theorem intCastRat_def (p : ℕ) [Fact p.Prime] : ⇑(intCastRat p) = Int.cast := rfl

/-- Evaluation of `DeltaRingHom.intCastRat p` on an integer `n : ℤ`. -/
@[simp, grind =]
theorem intCastRat_apply {p : ℕ} [Fact p.Prime] (n : ℤ) : intCastRat p n = (n : ℚ) := rfl

/-- The canonical `δ`-ring homomorphism `ℤ →δ[p] ℚ` is injective. -/
theorem intCastRat_injective (p : ℕ) [Fact p.Prime] : Function.Injective (intCastRat p) :=
  Int.cast_injective
end DeltaRingHom

namespace Subring

/-- A subring `S` of a `δ`-ring `A` is a *`δ`-subring* if it is closed under `DeltaRing.delta p`. -/
class IsDeltaSubring (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (S : Subring A) : Prop where
  /-- Closure of a `δ`-subring under `DeltaRing.delta p`. -/
  delta_mem' : ∀ ⦃x : A⦄, x ∈ S → DeltaRing.delta p x ∈ S

section IsDeltaSubringAPI
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]
/-- A subring `S` is a `δ`-subring if and only if it is closed under `DeltaRing.delta p`. -/
@[grind =]
theorem isDeltaSubring_iff {S : Subring A} :
    IsDeltaSubring p S ↔ ∀ x ∈ S, DeltaRing.delta p x ∈ S :=
  ⟨fun h _ hx ↦ h.delta_mem' hx, fun h ↦ ⟨h⟩⟩

/-- An element of a `δ`-subring has its `p`-derivation in the subring. -/
theorem IsDeltaSubring.delta_mem {S : Subring A} (hS : IsDeltaSubring p S) {x : A} (hx : x ∈ S) :
    DeltaRing.delta p x ∈ S :=
  hS.delta_mem' hx

/-- Every `δ`-subring is closed under `DeltaRing.frobeniusLift p`. -/
theorem IsDeltaSubring.frobeniusLift_mem {S : Subring A} (hS : IsDeltaSubring p S) {x : A}
    (hx : x ∈ S) : DeltaRing.frobeniusLift p x ∈ S := by
  rw [DeltaRing.frobeniusLift_apply]
  exact S.add_mem (S.pow_mem hx p) (S.mul_mem (natCast_mem S p) (hS.delta_mem hx))

/-- The top subring `⊤` is a `δ`-subring. -/
instance instIsDeltaSubringTop : IsDeltaSubring p (⊤ : Subring A) where
  delta_mem' _ _ := mem_top _

/-- The bottom subring `⊥` (the image of `ℤ`) is a `δ`-subring in every `δ`-ring. -/
instance instIsDeltaSubringBot : IsDeltaSubring p (⊥ : Subring A) where
  delta_mem' x hx := by
    obtain ⟨n, rfl⟩ := mem_bot.mp hx
    rw [DeltaRing.delta_intCast]
    exact intCast_mem ⊥ _

/-- Binary intersection of `δ`-subrings is a `δ`-subring. -/
instance instIsDeltaSubringInf (S₁ S₂ : Subring A) [h₁ : IsDeltaSubring p S₁]
    [h₂ : IsDeltaSubring p S₂] : IsDeltaSubring p (S₁ ⊓ S₂) where
  delta_mem' _ hx := ⟨h₁.delta_mem hx.1, h₂.delta_mem hx.2⟩

/-- Indexed infimum of `δ`-subrings is a `δ`-subring. -/
instance instIsDeltaSubringIInf {ι : Sort*} {S : ι → Subring A} [h : ∀ i, IsDeltaSubring p (S i)] :
    IsDeltaSubring p (⨅ i, S i) where
  delta_mem' _ hx := mem_iInf.mpr fun i ↦ (h i).delta_mem (mem_iInf.mp hx i)

/-- Preimage of a `δ`-subring along a `δ`-ring homomorphism is a `δ`-subring. -/
theorem isDeltaSubring_comap (f : A →δ[p] B) {T : Subring B} [hT : IsDeltaSubring p T] :
    IsDeltaSubring p (T.comap f.toRingHom) :=
  ⟨fun x hx ↦ by
    change f (DeltaRing.delta p x) ∈ T
    rw [f.map_delta]
    exact hT.delta_mem hx⟩

/-- Image of a `δ`-subring along a `δ`-ring homomorphism is a `δ`-subring. -/
theorem isDeltaSubring_map (f : A →δ[p] B) {S : Subring A} [hS : IsDeltaSubring p S] :
    IsDeltaSubring p (S.map f.toRingHom) :=
  ⟨by
    rintro y ⟨x, hx, hy⟩
    exact ⟨DeltaRing.delta p x, hS.delta_mem hx, by rw [f.toRingHom_apply, f.map_delta, ← hy]; rfl⟩⟩

/-- Induced `δ`-ring structure on a `δ`-subring `S : Subring A`. -/
instance instDeltaRing (S : Subring A) [hS : IsDeltaSubring p S] : DeltaRing p S where
  delta' x := ⟨DeltaRing.delta p (x : A), hS.delta_mem x.2⟩
  delta_zero' := Subtype.ext DeltaRing.delta_zero
  delta_one' := Subtype.ext DeltaRing.delta_one
  delta_add' x y := Subtype.ext <| by
    have hc := DeltaRing.map_carry p S.subtype x y
    push_cast
    rw [DeltaRing.delta_add]
    exact congrArg (DeltaRing.delta p (x : A) + DeltaRing.delta p (y : A) - ·) hc.symm
  delta_mul' x y := Subtype.ext <| by
    push_cast
    exact DeltaRing.delta_mul (x : A) (y : A)

/-- Coercion of `DeltaRing.delta p x` from a `δ`-subring `S` to `A`. -/
@[simp, grind =]
theorem coe_delta (S : Subring A) [IsDeltaSubring p S] (x : S) :
    ((DeltaRing.delta p x : S) : A) = DeltaRing.delta p (x : A) := rfl

/-- Coercion of `DeltaRing.frobeniusLift p x` from a `δ`-subring `S` to `A`. -/
@[simp, grind =]
theorem coe_frobeniusLift (S : Subring A) [IsDeltaSubring p S] (x : S) :
    ((DeltaRing.frobeniusLift p x : S) : A) = DeltaRing.frobeniusLift p (x : A) := by
  simp [DeltaRing.frobeniusLift_apply]

/-- `Subring.instDeltaRing S` is the unique `δ`-ring structure on a `δ`-subring `S` for which the
inclusion `S →+* A` commutes with `DeltaRing.delta p`. -/
theorem eq_instDeltaRing (S : Subring A) [IsDeltaSubring p S] (inst : DeltaRing p S)
    (h : ∀ x : S, ((@DeltaRing.delta p _ S _ inst x : S) : A) = DeltaRing.delta p (x : A)) :
    inst = instDeltaRing S :=
  DeltaRing.ext fun x ↦ Subtype.ext (h x)

/-- Canonical inclusion `S →δ[p] A` of a `δ`-subring as a bundled `δ`-ring homomorphism. -/
@[expose]
def subtypeDeltaRingHom (S : Subring A) [IsDeltaSubring p S] : S →δ[p] A where
  toRingHom := S.subtype
  map_delta' _ := rfl

/-- Evaluation of the inclusion `S.subtypeDeltaRingHom` on an element `x : S`. -/
@[simp, grind =]
theorem subtypeDeltaRingHom_apply (S : Subring A) [IsDeltaSubring p S] (x : S) :
    S.subtypeDeltaRingHom (p := p) x = (x : A) := rfl

/-- Restricts a ring homomorphism `f : A →+* B` to a `δ`-subring `S` contained in
`DeltaRing.compatSubring p f`. -/
@[expose]
def restrictDeltaRingHom (S : Subring A) [IsDeltaSubring p S] (f : A →+* B)
    (hS : S ≤ DeltaRing.compatSubring p f) : S →δ[p] B where
  toRingHom := f.comp S.subtype
  map_delta' x := DeltaRing.mem_compatSubring_iff.mp (hS x.2)

/-- Evaluation of `S.restrictDeltaRingHom f hS` on an element `x : S`. -/
@[simp, grind =]
theorem restrictDeltaRingHom_apply (S : Subring A) [IsDeltaSubring p S] (f : A →+* B)
    (hS : S ≤ DeltaRing.compatSubring p f) (x : S) :
    S.restrictDeltaRingHom f hS x = f (x : A) := rfl
end IsDeltaSubringAPI
end Subring

namespace DeltaRing
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]

/-- For a bundled `δ`-ring homomorphism `f : A →δ[p] B`, `compatSubring p f.toRingHom = ⊤`. -/
@[simp, grind =]
theorem compatSubring_toRingHom (f : A →δ[p] B) : compatSubring p f.toRingHom = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ f.map_delta x

/-- If `B` is `p`-torsion-free and `f : A →+* B` intertwines `frobeniusLift p`, then
`compatSubring p f = ⊤` (in particular, `Subring.IsDeltaSubring p (compatSubring p f)`). -/
theorem compatSubring_eq_top_of_map_frobeniusLift (hp : IsSMulRegular B (p : B)) (f : A →+* B)
    (hf : ∀ x : A, f (frobeniusLift p x) = frobeniusLift p (f x)) :
    compatSubring p f = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_compatSubring_iff]
  have h := hf x
  rw [frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast, frobeniusLift_apply,
    add_right_inj] at h
  exact hp (by simpa only [smul_eq_mul] using h)
end DeltaRing

namespace DeltaRingHom
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]

/-- The range of a `δ`-ring homomorphism is a `δ`-subring of the codomain. -/
instance range_isDeltaSubring (f : A →δ[p] B) : Subring.IsDeltaSubring p f.toRingHom.range where
  delta_mem' := fun _ ⟨a, ha⟩ ↦
    ⟨DeltaRing.delta p a, by rw [toRingHom_apply, f.map_delta, ← ha]; rfl⟩

/-- The equalizer subring of two `δ`-ring homomorphisms is a `δ`-subring. -/
instance eqLocus_isDeltaSubring (f g : A →δ[p] B) :
    Subring.IsDeltaSubring p (f.toRingHom.eqLocus g.toRingHom) where
  delta_mem' x hx := by
    change f (DeltaRing.delta p x) = g (DeltaRing.delta p x)
    have hfg : f x = g x := hx
    rw [f.map_delta, g.map_delta, hfg]

/-- Corestriction `A →δ[p] f.toRingHom.range` of a `δ`-ring homomorphism onto its range. -/
@[expose]
def rangeRestrict (f : A →δ[p] B) : A →δ[p] f.toRingHom.range where
  toRingHom := f.toRingHom.rangeRestrict
  map_delta' a := Subtype.ext (f.map_delta a)

/-- Coercion of `f.rangeRestrict a` to the codomain `B` equals `f a`. -/
@[simp, grind =]
theorem coe_rangeRestrict (f : A →δ[p] B) (a : A) : (f.rangeRestrict a : B) = f a := rfl
end DeltaRingHom

namespace Ideal

section CarryMem
variable {p : ℕ} {A : Type*} [CommRing A]
/-- For any ideal `I`, `x ∈ I`, and `y : A`, the carry `DeltaRing.carry p x y` lies in `I`. -/
theorem carry_mem_left {I : Ideal A} {x : A} (hx : x ∈ I) (y : A) :
    DeltaRing.carry p x y ∈ I := by
  rw [DeltaRing.carry_def]
  exact I.sum_mem fun i hi ↦
    I.mul_mem_right _ (I.mul_mem_left _ (I.pow_mem_of_mem hx i (Finset.mem_Ioo.mp hi).1))

/-- For any ideal `I`, `x : A`, and `y ∈ I`, the carry `DeltaRing.carry p x y` lies in `I`. -/
theorem carry_mem_right {I : Ideal A} (x : A) {y : A} (hy : y ∈ I) :
    DeltaRing.carry p x y ∈ I := by
  rw [DeltaRing.carry_comm]
  exact carry_mem_left hy x
end CarryMem

/-- An ideal `I` of a `δ`-ring `A` is a *`δ`-ideal* if it is closed under `DeltaRing.delta p`. -/
class IsDeltaIdeal (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : Prop where
  /-- Closure of a `δ`-ideal under `DeltaRing.delta p`. -/
  delta_mem' : ∀ ⦃x : A⦄, x ∈ I → DeltaRing.delta p x ∈ I

/-- The `δ`-ideal of `A` generated by `S ⊆ A`, defined as the intersection of all `δ`-ideals
containing `S`. -/
@[expose]
def deltaIdealSpan (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (S : Set A) : Ideal A :=
  sInf {I : Ideal A | S ⊆ I ∧ IsDeltaIdeal p I}

section IsDeltaIdealAPI
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]
/-- An ideal `I` is a `δ`-ideal if and only if it is closed under `DeltaRing.delta p`. -/
@[grind =]
theorem isDeltaIdeal_iff {I : Ideal A} :
    IsDeltaIdeal p I ↔ ∀ x ∈ I, DeltaRing.delta p x ∈ I :=
  ⟨fun h _ hx ↦ h.delta_mem' hx, fun h ↦ ⟨h⟩⟩

/-- An element of a `δ`-ideal has its `p`-derivation in the ideal. -/
theorem IsDeltaIdeal.delta_mem {I : Ideal A} (hI : IsDeltaIdeal p I) {x : A} (hx : x ∈ I) :
    DeltaRing.delta p x ∈ I :=
  hI.delta_mem' hx

/-- Every `δ`-ideal is closed under `DeltaRing.frobeniusLift p`. -/
theorem IsDeltaIdeal.frobeniusLift_mem {I : Ideal A} (hI : IsDeltaIdeal p I) {x : A}
    (hx : x ∈ I) : DeltaRing.frobeniusLift p x ∈ I := by
  rw [DeltaRing.frobeniusLift_apply]
  exact I.add_mem (I.pow_mem_of_mem hx p (Fact.out : p.Prime).pos)
    (I.mul_mem_left _ (hI.delta_mem hx))

/-- The zero ideal `⊥` is a `δ`-ideal. -/
instance instIsDeltaIdealBot : IsDeltaIdeal p (⊥ : Ideal A) where
  delta_mem' x hx := by
    rw [mem_bot.mp hx, DeltaRing.delta_zero]
    exact (⊥ : Ideal A).zero_mem

/-- The unit ideal `⊤` is a `δ`-ideal. -/
instance instIsDeltaIdealTop : IsDeltaIdeal p (⊤ : Ideal A) where
  delta_mem' _ _ := Submodule.mem_top

/-- Binary intersection of `δ`-ideals is a `δ`-ideal. -/
instance instIsDeltaIdealInf (I J : Ideal A) [hI : IsDeltaIdeal p I] [hJ : IsDeltaIdeal p J] :
    IsDeltaIdeal p (I ⊓ J) where
  delta_mem' _ hx := ⟨hI.delta_mem hx.1, hJ.delta_mem hx.2⟩

/-- Indexed infimum of `δ`-ideals is a `δ`-ideal. -/
instance instIsDeltaIdealIInf {ι : Sort*} {I : ι → Ideal A} [h : ∀ i, IsDeltaIdeal p (I i)] :
    IsDeltaIdeal p (⨅ i, I i) where
  delta_mem' _ hx := mem_iInf.mpr fun i ↦ (h i).delta_mem (mem_iInf.mp hx i)

/-- Arbitrary intersections (`sInf`) of `δ`-ideals are `δ`-ideals. -/
theorem isDeltaIdeal_sInf {ℐ : Set (Ideal A)} (hℐ : ∀ I ∈ ℐ, IsDeltaIdeal p I) :
    IsDeltaIdeal p (sInf ℐ) where
  delta_mem' _ hx := mem_sInf.mpr fun I hI ↦ (hℐ I hI).delta_mem (mem_sInf.mp hx hI)

/-- Definitional formula for `Ideal.deltaIdealSpan`. -/
theorem deltaIdealSpan_def (S : Set A) :
    deltaIdealSpan p S = sInf {I : Ideal A | S ⊆ I ∧ IsDeltaIdeal p I} := rfl

/-- Every generating element of `S` lies in `Ideal.deltaIdealSpan p S`. -/
theorem subset_deltaIdealSpan {S : Set A} : S ⊆ deltaIdealSpan p S :=
  fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI.1 hx

/-- `Ideal.deltaIdealSpan p S` is a `δ`-ideal. -/
instance instIsDeltaIdealSpan (S : Set A) : IsDeltaIdeal p (deltaIdealSpan p S) :=
  isDeltaIdeal_sInf fun _ hI ↦ hI.2

/-- Galois-insertion law: for any `δ`-ideal `I`, `deltaIdealSpan p S ≤ I` iff `S ⊆ I`. -/
@[simp, grind =]
theorem deltaIdealSpan_le_iff {S : Set A} {I : Ideal A} [inst : IsDeltaIdeal p I] :
    deltaIdealSpan p S ≤ I ↔ S ⊆ I :=
  ⟨fun h ↦ subset_deltaIdealSpan.trans h, fun h ↦ sInf_le ⟨h, inst⟩⟩

/-- Binary supremum `I ⊔ J` of two `δ`-ideals is a `δ`-ideal. -/
instance instIsDeltaIdealSup (I J : Ideal A) [hI : IsDeltaIdeal p I] [hJ : IsDeltaIdeal p J] :
    IsDeltaIdeal p (I ⊔ J) where
  delta_mem' z hz := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [DeltaRing.delta_add]
    exact (I ⊔ J).sub_mem
      ((I ⊔ J).add_mem (mem_sup_left (hI.delta_mem hx)) (mem_sup_right (hJ.delta_mem hy)))
      (mem_sup_left (carry_mem_left hx y))

/-- Indexed supremum `⨆ i, I i` of `δ`-ideals is a `δ`-ideal. -/
instance instIsDeltaIdealISup {ι : Sort*} {I : ι → Ideal A} [h : ∀ i, IsDeltaIdeal p (I i)] :
    IsDeltaIdeal p (⨆ i, I i) where
  delta_mem' z hz := by
    let K : Ideal A := ⨆ i, I i
    let M : Ideal A :=
      { carrier := {x : A | x ∈ K ∧ DeltaRing.delta p x ∈ K}
        zero_mem' := ⟨K.zero_mem, by rw [DeltaRing.delta_zero]; exact K.zero_mem⟩
        add_mem' := fun {x y} hx hy ↦ ⟨K.add_mem hx.1 hy.1, by
          rw [DeltaRing.delta_add]
          exact K.sub_mem (K.add_mem hx.2 hy.2) (carry_mem_left hx.1 y)⟩
        smul_mem' := fun a {x} hx ↦ ⟨K.mul_mem_left a hx.1, by
          change DeltaRing.delta p (a * x) ∈ K
          rw [DeltaRing.delta_mul]
          exact K.add_mem
            (K.add_mem (K.mul_mem_left _ hx.2)
              (K.mul_mem_right _ (K.pow_mem_of_mem hx.1 p (Fact.out : p.Prime).pos)))
            (K.mul_mem_left _ hx.2)⟩ }
    have hle : K ≤ M := iSup_le fun i x hx ↦
      ⟨Ideal.mem_iSup_of_mem i hx, Ideal.mem_iSup_of_mem i ((h i).delta_mem hx)⟩
    exact (hle hz).2

/-- Preimage of a `δ`-ideal along a `δ`-ring homomorphism is a `δ`-ideal. -/
theorem isDeltaIdeal_comap (f : A →δ[p] B) {I : Ideal B} [hI : IsDeltaIdeal p I] :
    IsDeltaIdeal p (I.comap f.toRingHom) :=
  ⟨fun x hx ↦ by
    change f (DeltaRing.delta p x) ∈ I
    rw [f.map_delta]
    exact hI.delta_mem hx⟩

/-- Congruence mod a `δ`-ideal is preserved by `DeltaRing.delta p`. -/
theorem delta_sub_mem_of_sub_mem {I : Ideal A} [hI : IsDeltaIdeal p I] {x y : A}
    (hxy : x - y ∈ I) : DeltaRing.delta p x - DeltaRing.delta p y ∈ I := by
  have hx : x = y + (x - y) := (add_sub_cancel y x).symm
  have hd : DeltaRing.delta p x - DeltaRing.delta p y =
      DeltaRing.delta p (x - y) - DeltaRing.carry p y (x - y) := by
    have hadd := DeltaRing.delta_add (p := p) y (x - y)
    rw [← hx] at hadd
    linear_combination hadd
  rw [hd]
  exact I.sub_mem (hI.delta_mem hxy) (carry_mem_right y hxy)
end IsDeltaIdealAPI

namespace Quotient
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]

/-- Induced quotient `δ`-ring structure on `A ⧸ I` for a `δ`-ideal `I`. -/
instance instDeltaRing (I : Ideal A) [IsDeltaIdeal p I] : DeltaRing p (A ⧸ I) where
  delta' x := Quotient.liftOn' x (fun a ↦ Ideal.Quotient.mk I (DeltaRing.delta p a))
    fun a b hab ↦ by
      have hmk : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := Quotient.sound hab
      exact Ideal.Quotient.eq.mpr (delta_sub_mem_of_sub_mem (Ideal.Quotient.eq.mp hmk))
  delta_zero' := by
    change Ideal.Quotient.mk I (DeltaRing.delta p 0) = 0
    rw [DeltaRing.delta_zero, map_zero]
  delta_one' := by
    change Ideal.Quotient.mk I (DeltaRing.delta p 1) = 0
    rw [DeltaRing.delta_one, map_zero]
  delta_add' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ by
    change Ideal.Quotient.mk I (DeltaRing.delta p (a + b)) =
      Ideal.Quotient.mk I (DeltaRing.delta p a) + Ideal.Quotient.mk I (DeltaRing.delta p b) -
        DeltaRing.carry p (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b)
    rw [DeltaRing.delta_add, map_sub, map_add, DeltaRing.map_carry]
  delta_mul' := fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ by
    change Ideal.Quotient.mk I (DeltaRing.delta p (a * b)) =
      Ideal.Quotient.mk I a ^ p * Ideal.Quotient.mk I (DeltaRing.delta p b) +
        Ideal.Quotient.mk I b ^ p * Ideal.Quotient.mk I (DeltaRing.delta p a) +
        (p : A ⧸ I) * Ideal.Quotient.mk I (DeltaRing.delta p a) *
          Ideal.Quotient.mk I (DeltaRing.delta p b)
    rw [DeltaRing.delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]

/-- Evaluation of `DeltaRing.delta p` on a quotient class `Ideal.Quotient.mk I a`. -/
@[simp, grind =]
theorem delta_mk (I : Ideal A) [IsDeltaIdeal p I] (a : A) :
    DeltaRing.delta p (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (DeltaRing.delta p a) := rfl

/-- Evaluation of `DeltaRing.frobeniusLift p` on a quotient class `Ideal.Quotient.mk I a`. -/
@[simp, grind =]
theorem frobeniusLift_mk (I : Ideal A) [IsDeltaIdeal p I] (a : A) :
    DeltaRing.frobeniusLift p (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (DeltaRing.frobeniusLift p a) := by
  simp [DeltaRing.frobeniusLift_apply]

/-- `Ideal.Quotient.instDeltaRing I` is the unique `δ`-ring structure on `A ⧸ I` for which
`Ideal.Quotient.mk I` commutes with `DeltaRing.delta p`. -/
theorem eq_instDeltaRing (I : Ideal A) [IsDeltaIdeal p I] (inst : DeltaRing p (A ⧸ I))
    (h : ∀ a : A,
      @DeltaRing.delta p _ (A ⧸ I) _ inst (Ideal.Quotient.mk I a) =
        Ideal.Quotient.mk I (DeltaRing.delta p a)) :
    inst = instDeltaRing I :=
  DeltaRing.ext fun x ↦ Quotient.inductionOn' x fun a ↦ by
    have hmk : (Quotient.mk'' a : A ⧸ I) = Ideal.Quotient.mk I a := rfl
    rw [hmk]
    exact (h a).trans (delta_mk I a).symm

/-- Canonical quotient projection `A →δ[p] A ⧸ I` for a `δ`-ideal `I`. -/
@[expose]
def mkDeltaRingHom (I : Ideal A) [IsDeltaIdeal p I] : A →δ[p] A ⧸ I where
  toRingHom := Ideal.Quotient.mk I
  map_delta' _ := rfl

/-- Underlying ring homomorphism of `Ideal.Quotient.mkDeltaRingHom`. -/
theorem mkDeltaRingHom_def (I : Ideal A) [IsDeltaIdeal p I] :
    (mkDeltaRingHom (p := p) I).toRingHom = Ideal.Quotient.mk I := rfl

/-- Evaluation of `Ideal.Quotient.mkDeltaRingHom I` agrees with `Ideal.Quotient.mk I`. -/
@[simp, grind =]
theorem mkDeltaRingHom_apply (I : Ideal A) [IsDeltaIdeal p I] (a : A) :
    mkDeltaRingHom (p := p) I a = Ideal.Quotient.mk I a := rfl

/-- Universal quotient lift `(A ⧸ I) →δ[p] B` of a `δ`-ring homomorphism vanishing on `I`. -/
@[expose]
def liftDeltaRingHom (I : Ideal A) [IsDeltaIdeal p I] (f : A →δ[p] B)
    (hf : ∀ a ∈ I, f a = 0) : A ⧸ I →δ[p] B where
  toRingHom := Ideal.Quotient.lift I f.toRingHom hf
  map_delta' x := Quotient.inductionOn' x fun a ↦ by
    have hmk : (Quotient.mk'' a : A ⧸ I) = Ideal.Quotient.mk I a := rfl
    change Ideal.Quotient.lift I f.toRingHom hf (DeltaRing.delta p (Quotient.mk'' a)) =
      DeltaRing.delta p (Ideal.Quotient.lift I f.toRingHom hf (Quotient.mk'' a))
    rw [hmk, delta_mk, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk,
      f.toRingHom_apply, f.toRingHom_apply, f.map_delta]

/-- Evaluation of `Ideal.Quotient.liftDeltaRingHom I f hf` on `Ideal.Quotient.mk I a`. -/
@[simp, grind =]
theorem liftDeltaRingHom_mk (I : Ideal A) [IsDeltaIdeal p I] (f : A →δ[p] B)
    (hf : ∀ a ∈ I, f a = 0) (a : A) :
    liftDeltaRingHom I f hf (Ideal.Quotient.mk I a) = f a := rfl

/-- Precomposing `Ideal.Quotient.liftDeltaRingHom I f hf` with `mkDeltaRingHom I` recovers `f`. -/
@[simp, grind =]
theorem liftDeltaRingHom_comp_mkDeltaRingHom (I : Ideal A) [IsDeltaIdeal p I] (f : A →δ[p] B)
    (hf : ∀ a ∈ I, f a = 0) :
    (liftDeltaRingHom I f hf).comp (mkDeltaRingHom I) = f := by
  ext a; rfl

/-- Universal property of the quotient `δ`-ring `A ⧸ I`. -/
@[expose]
def liftDeltaRingHomEquiv (I : Ideal A) [IsDeltaIdeal p I] :
    (A ⧸ I →δ[p] B) ≃ { f : A →δ[p] B // ∀ a ∈ I, f a = 0 } where
  toFun g := ⟨g.comp (mkDeltaRingHom I), fun a ha ↦ by
    rw [DeltaRingHom.comp_apply, mkDeltaRingHom_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      map_zero]⟩
  invFun f := liftDeltaRingHom I f.1 f.2
  left_inv g := by
    ext x
    exact Quotient.inductionOn' x fun _ ↦ rfl
  right_inv f := Subtype.ext (liftDeltaRingHom_comp_mkDeltaRingHom I f.1 f.2)

/-- Underlying `δ`-ring homomorphism of `Ideal.Quotient.liftDeltaRingHomEquiv I g`. -/
@[simp, grind =]
theorem liftDeltaRingHomEquiv_apply_coe (I : Ideal A) [IsDeltaIdeal p I] (g : A ⧸ I →δ[p] B) :
    (liftDeltaRingHomEquiv I g : A →δ[p] B) = g.comp (mkDeltaRingHom I) := rfl

/-- Inverse map of `Ideal.Quotient.liftDeltaRingHomEquiv I` is `liftDeltaRingHom I`. -/
@[simp, grind =]
theorem liftDeltaRingHomEquiv_symm_apply (I : Ideal A) [IsDeltaIdeal p I]
    (f : { f : A →δ[p] B // ∀ a ∈ I, f a = 0 }) :
    (liftDeltaRingHomEquiv I).symm f = liftDeltaRingHom I f.1 f.2 := rfl

/-- Universal property of the quotient `δ`-ring `A ⧸ deltaIdealSpan p S` by the `δ`-ideal
generated by `S`. -/
@[expose]
def liftSpanDeltaRingHomEquiv (S : Set A) :
    (A ⧸ deltaIdealSpan p S →δ[p] B) ≃ { f : A →δ[p] B // ∀ a ∈ S, f a = 0 } :=
  (liftDeltaRingHomEquiv (deltaIdealSpan p S)).trans
    (Equiv.subtypeEquivRight fun f ↦
      ⟨fun hf a ha ↦ hf a (subset_deltaIdealSpan ha), fun hf _ ha ↦
        RingHom.mem_ker.mp
          ((deltaIdealSpan_le_iff (I := RingHom.ker f.toRingHom)
            (inst := isDeltaIdeal_comap f (I := ⊥))).mpr
            (fun x hx ↦ RingHom.mem_ker.mpr (hf x hx)) ha)⟩)

/-- Underlying `δ`-ring homomorphism of `Ideal.Quotient.liftSpanDeltaRingHomEquiv S g`. -/
@[simp, grind =]
theorem liftSpanDeltaRingHomEquiv_apply_coe (S : Set A) (g : A ⧸ deltaIdealSpan p S →δ[p] B) :
    (liftSpanDeltaRingHomEquiv S g : A →δ[p] B) =
      g.comp (mkDeltaRingHom (deltaIdealSpan p S)) := rfl

/-- Evaluation of `(liftSpanDeltaRingHomEquiv S).symm f` on a quotient class modulo
`deltaIdealSpan p S`. -/
@[simp, grind =]
theorem liftSpanDeltaRingHomEquiv_symm_apply_mk (S : Set A)
    (f : { f : A →δ[p] B // ∀ a ∈ S, f a = 0 }) (a : A) :
    (liftSpanDeltaRingHomEquiv S).symm f (Ideal.Quotient.mk (deltaIdealSpan p S) a) =
      f.1 a := rfl
end Quotient
end Ideal

namespace DeltaRingHom
variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B]

/-- The kernel of a `δ`-ring homomorphism is a `δ`-ideal. -/
instance ker_isDeltaIdeal (f : A →δ[p] B) : Ideal.IsDeltaIdeal p (RingHom.ker f.toRingHom) where
  delta_mem' x hx := by
    rw [RingHom.mem_ker, toRingHom_apply] at hx ⊢
    rw [f.map_delta, hx, DeltaRing.delta_zero]

/-- First isomorphism theorem for `δ`-rings: `(A ⧸ ker f) ≃δ[p] range f`. -/
@[expose]
noncomputable def quotientKerEquivRange (f : A →δ[p] B) :
    (A ⧸ RingHom.ker f.toRingHom) ≃δ[p] f.toRingHom.range where
  toRingEquiv := RingHom.quotientKerEquivRange f.toRingHom
  map_delta' x := Quotient.inductionOn' x fun a ↦ Subtype.ext <| by
    have hmk : (Quotient.mk'' a : A ⧸ RingHom.ker f.toRingHom) =
        Ideal.Quotient.mk (RingHom.ker f.toRingHom) a := rfl
    change (RingHom.quotientKerEquivRange f.toRingHom
        (DeltaRing.delta p (Quotient.mk'' a)) : B) =
      ((DeltaRing.delta p (RingHom.quotientKerEquivRange f.toRingHom
        (Quotient.mk'' a)) : f.toRingHom.range) : B)
    rw [hmk, Ideal.Quotient.delta_mk, Subring.coe_delta]
    exact f.map_delta a

/-- Coercion to `B` of `DeltaRingHom.quotientKerEquivRange f` on a quotient class equals `f a`. -/
@[simp, grind =]
theorem coe_quotientKerEquivRange_mk (f : A →δ[p] B) (a : A) :
    (quotientKerEquivRange f (Ideal.Quotient.mk (RingHom.ker f.toRingHom) a) : B) = f a :=
  rfl
end DeltaRingHom

section Witnesses
variable (p : ℕ) [Fact p.Prime]
/-- Positive and negative proper subring witnesses for `Subring.IsDeltaSubring` on the nontrivial
polynomial ring `FreeDeltaRing p Unit`: `⊥` is a proper `δ`-subring, whereas the subring `ℤ[x_0]`
generated by `FreeDeltaRing.of p ()` is not closed under `δ`. -/
theorem Subring.exists_isDeltaSubring_and_not_isDeltaSubring :
    let A₀ := Algebra.adjoin ℤ ({FreeDeltaRing.of p ()} : Set (FreeDeltaRing p Unit))
    (⊥ : Subring (FreeDeltaRing p Unit)) ≠ ⊤ ∧
      Subring.IsDeltaSubring p (⊥ : Subring (FreeDeltaRing p Unit)) ∧
      ¬ Subring.IsDeltaSubring p A₀.toSubring := by
  let ev₀ : FreeDeltaRing p Unit →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) fun _ ↦ 0
  let ev₁ : FreeDeltaRing p Unit →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) fun ik : Unit × ℕ ↦ if ik.2 = 1 then 1 else 0
  let ev₂ : FreeDeltaRing p Unit →+* ℤ := MvPolynomial.eval₂Hom (RingHom.id ℤ) fun _ ↦ 1
  have hv₀_of : ev₀ (FreeDeltaRing.of p ()) = 0 := MvPolynomial.eval₂_X _ _ ((), 0)
  have hv₁_of : ev₁ (FreeDeltaRing.of p ()) = 0 := MvPolynomial.eval₂_X _ _ ((), 0)
  have hv₂_of : ev₂ (FreeDeltaRing.of p ()) = 1 := MvPolynomial.eval₂_X _ _ ((), 0)
  have hbot_ne : (⊥ : Subring (FreeDeltaRing p Unit)) ≠ ⊤ := by
    intro htop
    have hmem : FreeDeltaRing.of p () ∈ (⊥ : Subring (FreeDeltaRing p Unit)) :=
      htop ▸ Subring.mem_top _
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp hmem
    have h0 := congrArg ev₀ hn
    have h2 := congrArg ev₂ hn
    rw [map_intCast, Int.cast_id, hv₀_of] at h0
    rw [map_intCast, Int.cast_id, hv₂_of] at h2
    exact zero_ne_one (h0.symm.trans h2)
  refine ⟨hbot_ne, inferInstance, fun hS ↦ ?_⟩
  let A₀ : Subalgebra ℤ (FreeDeltaRing p Unit) :=
    Algebra.adjoin ℤ ({FreeDeltaRing.of p ()} : Set (FreeDeltaRing p Unit))
  have hx₀ : FreeDeltaRing.of p () ∈ A₀.toSubring :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  have hx₁ : FreeDeltaRing.jet p () 1 ∈ A₀ := by
    have hd := hS.delta_mem hx₀
    rwa [FreeDeltaRing.of_def, FreeDeltaRing.delta_jet] at hd
  let E : Subalgebra ℤ (FreeDeltaRing p Unit) :=
    { (ev₀.eqLocus ev₁).toSubsemiring with
      algebraMap_mem' := fun n ↦ by
        change ev₀ (algebraMap ℤ (FreeDeltaRing p Unit) n) =
          ev₁ (algebraMap ℤ (FreeDeltaRing p Unit) n)
        simp }
  have hle : A₀ ≤ E := Algebra.adjoin_le fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]
    exact hv₀_of.trans hv₁_of.symm
  have heq : ev₀ (FreeDeltaRing.jet p () 1) = ev₁ (FreeDeltaRing.jet p () 1) := hle hx₁
  have hv₀ : ev₀ (FreeDeltaRing.jet p () 1) = 0 := MvPolynomial.eval₂_X _ _ ((), 1)
  have hv₁ : ev₁ (FreeDeltaRing.jet p () 1) = 1 := MvPolynomial.eval₂_X _ _ ((), 1)
  exact zero_ne_one (hv₀ ▸ hv₁ ▸ heq)

/-- In `ℤ`, the prime ideal `(p)` is not a `δ`-ideal since `δ(p) = 1 - p^(p - 1) ∉ (p)`. -/
theorem Ideal.not_isDeltaIdeal_span_p_int :
    ¬ Ideal.IsDeltaIdeal p (Ideal.span {(p : ℤ)}) := by
  intro hJ
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpJ : (p : ℤ) ∈ J := Ideal.mem_span_singleton_self (p : ℤ)
  have hdJ : DeltaRing.delta p (p : ℤ) ∈ J := hJ.delta_mem hpJ
  rw [DeltaRing.delta_natCast_p] at hdJ
  have hpowJ : (p : ℤ) ^ (p - 1) ∈ J :=
    J.pow_mem_of_mem hpJ (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have hone : (1 : ℤ) ∈ J := by
    have hsum := J.add_mem hdJ hpowJ
    rwa [sub_add_cancel] at hsum
  exact (DeltaRing.instIsPrimeSpanIntNatCast p).ne_top ((Ideal.eq_top_iff_one J).mpr hone)

/-- Positive and negative proper nonzero witnesses for `Ideal.IsDeltaIdeal`: the projection kernel
`ker(fst) ⊂ ℤ × ℤ` is a proper nonzero `δ`-ideal, whereas `(p) ⊂ ℤ` is a proper nonzero ideal that
is not a `δ`-ideal. -/
theorem Ideal.exists_isDeltaIdeal_and_not_isDeltaIdeal :
    (∃ I : Ideal (ℤ × ℤ), I ≠ ⊥ ∧ I ≠ ⊤ ∧ Ideal.IsDeltaIdeal p I) ∧
      (∃ J : Ideal ℤ, J ≠ ⊥ ∧ J ≠ ⊤ ∧ ¬ Ideal.IsDeltaIdeal p J) := by
  refine ⟨⟨RingHom.ker (DeltaRingHom.fst p ℤ ℤ).toRingHom, ?_, ?_, inferInstance⟩,
    ⟨Ideal.span {(p : ℤ)}, ?_, (DeltaRing.instIsPrimeSpanIntNatCast p).ne_top,
      Ideal.not_isDeltaIdeal_span_p_int p⟩⟩
  · intro hbot
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ RingHom.ker (DeltaRingHom.fst p ℤ ℤ).toRingHom := rfl
    rw [hbot, Ideal.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  · intro htop
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ RingHom.ker (DeltaRingHom.fst p ℤ ℤ).toRingHom :=
      htop ▸ Submodule.mem_top
    exact one_ne_zero hmem
  · intro hbot
    have hmem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self (p : ℤ)
    rw [hbot, Ideal.mem_bot] at hmem
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hmem

/-- Witness that `DeltaRing.compatSubring p f` for a general ring homomorphism `f : A →+* B` need
not be a `δ`-subring: first-order `δ`-compatibility at `x_0` does not imply compatibility at
`δ(x_0) = x_1`. -/
theorem DeltaRing.exists_not_isDeltaSubring_compatSubring :
    ∃ f : FreeDeltaRing p Unit →+* ℤ,
      ¬ Subring.IsDeltaSubring p (DeltaRing.compatSubring p f) := by
  let f : FreeDeltaRing p Unit →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) fun ik : Unit × ℕ ↦ if ik.2 = 2 then 1 else 0
  refine ⟨f, fun hS ↦ ?_⟩
  have h0 : f (FreeDeltaRing.jet p () 0) = 0 := MvPolynomial.eval₂_X _ _ ((), 0)
  have h1 : f (FreeDeltaRing.jet p () 1) = 0 := MvPolynomial.eval₂_X _ _ ((), 1)
  have h2 : f (FreeDeltaRing.jet p () 2) = 1 := MvPolynomial.eval₂_X _ _ ((), 2)
  have hx₀ : FreeDeltaRing.jet p () 0 ∈ DeltaRing.compatSubring p f := by
    rw [DeltaRing.mem_compatSubring_iff, FreeDeltaRing.delta_jet, h0, h1, DeltaRing.delta_zero]
  have hx₁ : FreeDeltaRing.jet p () 1 ∈ DeltaRing.compatSubring p f := by
    have hd := hS.delta_mem hx₀
    rwa [FreeDeltaRing.delta_jet] at hd
  rw [DeltaRing.mem_compatSubring_iff, FreeDeltaRing.delta_jet, h1, h2, DeltaRing.delta_zero] at hx₁
  exact one_ne_zero hx₁
end Witnesses
