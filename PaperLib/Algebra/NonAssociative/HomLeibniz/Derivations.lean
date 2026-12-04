module

public import PaperLib.Algebra.NonAssociative.HomLeibniz.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Generalized Derivations, Centroids, Ideals, and Nilpotency of Hom-Leibniz Algebras

Generalized `(λ, μ, γ)`-`α^k`-derivations, `α^k`-derivations, `α^k`-centroids,
`α^k`-central derivations, characteristic nilpotency, two-sided Hom-Leibniz ideals,
indecomposability, and centroid smallness for left Hom-Leibniz algebras over an arbitrary
commutative ring `R`.

## Main declarations

- `LeftHomLeibnizAlgebra.IsGenAlphaPowDerivation`, `LeftHomLeibnizAlgebra.IsAlphaPowDerivation`,
  `LeftHomLeibnizAlgebra.IsAlphaPowCentroid`,
  `LeftHomLeibnizAlgebra.IsAlphaPowCentralDerivation`: predicates for generalized derivations,
  `α^k`-derivations, `α^k`-centroids, and `α^k`-central derivations.
- `LeftHomLeibnizAlgebra.genAlphaPowDerivationSubmodule`,
  `LeftHomLeibnizAlgebra.alphaPowDerivationSubmodule`,
  `LeftHomLeibnizAlgebra.alphaPowCentroidSubmodule`,
  `LeftHomLeibnizAlgebra.alphaPowCentralDerivationSubmodule`,
  `LeftHomLeibnizAlgebra.derivationLieSubalgebra`, `LeftHomLeibnizAlgebra.IsCharNilpotent`:
  submodule and Lie subalgebra carriers, scalar membership in `Γ_{α^0}`, and characteristic
  nilpotency.
- `LeftHomLeibnizAlgebra.isAlphaPowDerivation_iff_gen`,
  `LeftHomLeibnizAlgebra.isGenAlphaPowDerivation_one_one_zero`,
  `LeftHomLeibnizAlgebra.isAlphaPowCentroid_iff_gen`,
  `LeftHomLeibnizAlgebra.isAlphaPowCentralDerivation_iff_der_and_centroid`: exact relations
  among generalized derivations, centroids, and central derivations.
- `LeftHomLeibnizAlgebra.Ideal`, `LeftHomLeibnizAlgebra.Ideal.toLeftHomLeibnizAlgebra`,
  `LeftHomLeibnizAlgebra.IsIndecomposable`, `LeftHomLeibnizAlgebra.HasDirectSmallCentroid`,
  `LeftHomLeibnizAlgebra.IsSmallCentroid`,
  `LeftHomLeibnizAlgebra.isSmallCentroid_iff_of_isIndecomposable`: two-sided Hom-Leibniz ideals,
  indecomposability, and centroid smallness.
-/

public section

universe u v

namespace LeftHomLeibnizAlgebra

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]

/-- A `(λ, μ, γ)`-`α^k`-derivation (generalized `α^k`-derivation) of `H` is an `R`-linear
endomorphism `d : L →ₗ[R] L` commuting with `H.twist` and satisfying
`λ • d([x, y]) = μ • [d(x), α^k(y)] + γ • [α^k(x), d(y)]` for all `x, y : L`. -/
@[expose] def IsGenAlphaPowDerivation (H : LeftHomLeibnizAlgebra R L) (lam mu gam : R) (k : ℕ)
    (d : Module.End R L) : Prop :=
  d.comp H.twist = H.twist.comp d ∧
    ∀ x y : L,
      lam • d (H.bracket x y) =
        mu • H.bracket (d x) (H.twistPow k y) + gam • H.bracket (H.twistPow k x) (d y)

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsGenAlphaPowDerivation`. -/
theorem isGenAlphaPowDerivation_def (H : LeftHomLeibnizAlgebra R L) (lam mu gam : R) (k : ℕ)
    (d : Module.End R L) :
    H.IsGenAlphaPowDerivation lam mu gam k d =
      (d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          lam • d (H.bracket x y) =
            mu • H.bracket (d x) (H.twistPow k y) + gam • H.bracket (H.twistPow k x) (d y)) :=
  rfl

/-- Characterization of `LeftHomLeibnizAlgebra.IsGenAlphaPowDerivation`. -/
@[simp, grind =]
theorem isGenAlphaPowDerivation_iff {H : LeftHomLeibnizAlgebra R L} {lam mu gam : R} {k : ℕ}
    {d : Module.End R L} :
    H.IsGenAlphaPowDerivation lam mu gam k d ↔
      d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          lam • d (H.bracket x y) =
            mu • H.bracket (d x) (H.twistPow k y) + gam • H.bracket (H.twistPow k x) (d y) :=
  Iff.rfl

/-- An `α^k`-derivation of `H`: `d ∘ α = α ∘ d` and
`d([x, y]) = [d(x), α^k(y)] + [α^k(x), d(y)]`. -/
@[expose] def IsAlphaPowDerivation (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) : Prop :=
  d.comp H.twist = H.twist.comp d ∧
    ∀ x y : L,
      d (H.bracket x y) = H.bracket (d x) (H.twistPow k y) + H.bracket (H.twistPow k x) (d y)

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsAlphaPowDerivation`. -/
theorem isAlphaPowDerivation_def (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (d : Module.End R L) :
    H.IsAlphaPowDerivation k d =
      (d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) =
            H.bracket (d x) (H.twistPow k y) + H.bracket (H.twistPow k x) (d y)) :=
  rfl

/-- Characterization of `LeftHomLeibnizAlgebra.IsAlphaPowDerivation`. -/
@[simp, grind =]
theorem isAlphaPowDerivation_iff {H : LeftHomLeibnizAlgebra R L} {k : ℕ} {d : Module.End R L} :
    H.IsAlphaPowDerivation k d ↔
      d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) =
            H.bracket (d x) (H.twistPow k y) + H.bracket (H.twistPow k x) (d y) :=
  Iff.rfl

/-- `α^k`-derivations coincide with `(1, 1, 1)`-`α^k`-derivations. -/
theorem isAlphaPowDerivation_iff_gen (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    H.IsAlphaPowDerivation k d ↔ H.IsGenAlphaPowDerivation 1 1 1 k d := by
  simp [IsAlphaPowDerivation, IsGenAlphaPowDerivation]

/-- An `α^k`-centroid element of `H`: `d ∘ α = α ∘ d` and
`d([x, y]) = [d(x), α^k(y)] = [α^k(x), d(y)]`. -/
@[expose] def IsAlphaPowCentroid (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) : Prop :=
  d.comp H.twist = H.twist.comp d ∧
    ∀ x y : L,
      d (H.bracket x y) = H.bracket (d x) (H.twistPow k y) ∧
        d (H.bracket x y) = H.bracket (H.twistPow k x) (d y)

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsAlphaPowCentroid`. -/
theorem isAlphaPowCentroid_def (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (d : Module.End R L) :
    H.IsAlphaPowCentroid k d =
      (d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) = H.bracket (d x) (H.twistPow k y) ∧
            d (H.bracket x y) = H.bracket (H.twistPow k x) (d y)) :=
  rfl

/-- Characterization of `LeftHomLeibnizAlgebra.IsAlphaPowCentroid`. -/
@[simp, grind =]
theorem isAlphaPowCentroid_iff {H : LeftHomLeibnizAlgebra R L} {k : ℕ} {d : Module.End R L} :
    H.IsAlphaPowCentroid k d ↔
      d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) = H.bracket (d x) (H.twistPow k y) ∧
            d (H.bracket x y) = H.bracket (H.twistPow k x) (d y) :=
  Iff.rfl

/-- `Der_{α^k}^{(1, 1, 0)}(H)` enforces the left centroid equation
`d([x, y]) = [d(x), α^k(y)]`. -/
theorem isGenAlphaPowDerivation_one_one_zero (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    H.IsGenAlphaPowDerivation 1 1 0 k d ↔
      d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L, d (H.bracket x y) = H.bracket (d x) (H.twistPow k y) := by
  simp [IsGenAlphaPowDerivation]

/-- The `α^k`-centroid is the intersection of `(1, 1, 0)`- and `(1, 0, 1)`-`α^k`-derivations. -/
theorem isAlphaPowCentroid_iff_gen (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (d : Module.End R L) :
    H.IsAlphaPowCentroid k d ↔
      H.IsGenAlphaPowDerivation 1 1 0 k d ∧ H.IsGenAlphaPowDerivation 1 0 1 k d := by
  simp only [isAlphaPowCentroid_iff, isGenAlphaPowDerivation_iff, one_smul, zero_smul, add_zero,
    zero_add]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨⟨hc, fun x y ↦ (h x y).1⟩, ⟨hc, fun x y ↦ (h x y).2⟩⟩,
    fun ⟨⟨hc, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hc, fun x y ↦ ⟨h1 x y, h2 x y⟩⟩⟩

/-- An `α^k`-central derivation of `H`: `d ∘ α = α ∘ d` and
`d([x, y]) = [d(x), α^k(y)] = [α^k(x), d(y)] = 0`. -/
@[expose] def IsAlphaPowCentralDerivation (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) : Prop :=
  d.comp H.twist = H.twist.comp d ∧
    ∀ x y : L,
      d (H.bracket x y) = 0 ∧
        H.bracket (d x) (H.twistPow k y) = 0 ∧ H.bracket (H.twistPow k x) (d y) = 0

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsAlphaPowCentralDerivation`. -/
theorem isAlphaPowCentralDerivation_def (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    H.IsAlphaPowCentralDerivation k d =
      (d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) = 0 ∧
            H.bracket (d x) (H.twistPow k y) = 0 ∧ H.bracket (H.twistPow k x) (d y) = 0) :=
  rfl

/-- Characterization of `LeftHomLeibnizAlgebra.IsAlphaPowCentralDerivation`. -/
@[simp, grind =]
theorem isAlphaPowCentralDerivation_iff {H : LeftHomLeibnizAlgebra R L} {k : ℕ}
    {d : Module.End R L} :
    H.IsAlphaPowCentralDerivation k d ↔
      d.comp H.twist = H.twist.comp d ∧
        ∀ x y : L,
          d (H.bracket x y) = 0 ∧
            H.bracket (d x) (H.twistPow k y) = 0 ∧ H.bracket (H.twistPow k x) (d y) = 0 :=
  Iff.rfl

/-- Central `α^k`-derivations equal the intersection of `α^k`-derivations and `α^k`-centroids. -/
theorem isAlphaPowCentralDerivation_iff_der_and_centroid (H : LeftHomLeibnizAlgebra R L)
    (k : ℕ) (d : Module.End R L) :
    H.IsAlphaPowCentralDerivation k d ↔
      H.IsAlphaPowDerivation k d ∧ H.IsAlphaPowCentroid k d := by
  refine ⟨fun ⟨hc, hz⟩ ↦ ⟨⟨hc, fun x y ↦ ?_⟩, ⟨hc, fun x y ↦ ?_⟩⟩,
    fun ⟨⟨hc, hd⟩, ⟨_, hcent⟩⟩ ↦ ⟨hc, fun x y ↦ ?_⟩⟩
  · have h := hz x y; simp [h.1, h.2.1, h.2.2]
  · have h := hz x y; simp [h.1, h.2.1, h.2.2]
  · have h1 := (hcent x y).1
    have h2 := (hcent x y).2
    have hsum := hd x y
    rw [← h1, ← h2] at hsum
    have h0 : d (H.bracket x y) = 0 :=
      add_left_cancel (by rw [← hsum, add_zero])
    exact ⟨h0, by rw [← h1, h0], by rw [← h2, h0]⟩

/-- The `R`-submodule `Der_{α^k}^{(λ, μ, γ)}(H)` of generalized `α^k`-derivations. -/
def genAlphaPowDerivationSubmodule (H : LeftHomLeibnizAlgebra R L) (lam mu gam : R) (k : ℕ) :
    Submodule R (Module.End R L) where
  carrier := {d | H.IsGenAlphaPowDerivation lam mu gam k d}
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  add_mem' {d₁ d₂} h₁ h₂ :=
    ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
      fun x y ↦ by
        simp only [LinearMap.add_apply, smul_add, map_add, h₁.2 x y, h₂.2 x y]
        abel⟩
  smul_mem' r d h :=
    ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.1],
      fun x y ↦ by
        simp only [LinearMap.smul_apply, map_smul]
        rw [smul_comm lam r, h.2 x y, smul_add, smul_comm r mu, smul_comm r gam]⟩

@[simp, grind =]
theorem mem_genAlphaPowDerivationSubmodule_iff (H : LeftHomLeibnizAlgebra R L)
    (lam mu gam : R) (k : ℕ) (d : Module.End R L) :
    d ∈ H.genAlphaPowDerivationSubmodule lam mu gam k ↔
      H.IsGenAlphaPowDerivation lam mu gam k d := Iff.rfl

/-- The `R`-submodule `Der_{α^k}(H)` of `α^k`-derivations. -/
def alphaPowDerivationSubmodule (H : LeftHomLeibnizAlgebra R L) (k : ℕ) :
    Submodule R (Module.End R L) :=
  H.genAlphaPowDerivationSubmodule 1 1 1 k

@[simp, grind =]
theorem mem_alphaPowDerivationSubmodule_iff (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    d ∈ H.alphaPowDerivationSubmodule k ↔ H.IsAlphaPowDerivation k d := by
  simp [alphaPowDerivationSubmodule]

/-- The `R`-submodule `Γ_{α^k}(H)` of `α^k`-centroid elements. -/
def alphaPowCentroidSubmodule (H : LeftHomLeibnizAlgebra R L) (k : ℕ) :
    Submodule R (Module.End R L) where
  carrier := {d | H.IsAlphaPowCentroid k d}
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  add_mem' {d₁ d₂} h₁ h₂ :=
    ⟨by simp [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
      fun x y ↦ ⟨by simp [(h₁.2 x y).1, (h₂.2 x y).1], by simp [(h₁.2 x y).2, (h₂.2 x y).2]⟩⟩
  smul_mem' r d h :=
    ⟨by simp [LinearMap.smul_comp, LinearMap.comp_smul, h.1],
      fun x y ↦ ⟨by simp [(h.2 x y).1], by simp [(h.2 x y).2]⟩⟩

@[simp, grind =]
theorem mem_alphaPowCentroidSubmodule_iff (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    d ∈ H.alphaPowCentroidSubmodule k ↔ H.IsAlphaPowCentroid k d := Iff.rfl

/-- The `R`-submodule `ZDer_{α^k}(H)` of `α^k`-central derivations. -/
def alphaPowCentralDerivationSubmodule (H : LeftHomLeibnizAlgebra R L) (k : ℕ) :
    Submodule R (Module.End R L) :=
  H.alphaPowDerivationSubmodule k ⊓ H.alphaPowCentroidSubmodule k

@[simp, grind =]
theorem mem_alphaPowCentralDerivationSubmodule_iff (H : LeftHomLeibnizAlgebra R L) (k : ℕ)
    (d : Module.End R L) :
    d ∈ H.alphaPowCentralDerivationSubmodule k ↔ H.IsAlphaPowCentralDerivation k d := by
  rw [alphaPowCentralDerivationSubmodule, Submodule.mem_inf, mem_alphaPowDerivationSubmodule_iff,
    mem_alphaPowCentroidSubmodule_iff, ← isAlphaPowCentralDerivation_iff_der_and_centroid]

/-- The scalar multiple `r • id` always belongs to `Γ_{α^0}(H)`. -/
theorem smul_id_mem_alphaPowCentroidSubmodule_zero (H : LeftHomLeibnizAlgebra R L) (r : R) :
    r • (LinearMap.id : Module.End R L) ∈ H.alphaPowCentroidSubmodule 0 := by
  rw [mem_alphaPowCentroidSubmodule_iff]
  refine ⟨?_, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
  · simp
  · simp

section DerivationLieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie subalgebra `Der_{α^0}(H)` inside `Module.End R L`. -/
def derivationLieSubalgebra (H : LeftHomLeibnizAlgebra R L) :
    LieSubalgebra R (Module.End R L) :=
  { H.alphaPowDerivationSubmodule 0 with
    lie_mem' := fun {d₁ d₂} h₁ h₂ ↦ by
      change d₁ ∈ H.alphaPowDerivationSubmodule 0 at h₁
      change d₂ ∈ H.alphaPowDerivationSubmodule 0 at h₂
      change ⁅d₁, d₂⁆ ∈ H.alphaPowDerivationSubmodule 0
      rw [mem_alphaPowDerivationSubmodule_iff] at h₁ h₂ ⊢
      refine ⟨?_, fun x y ↦ ?_⟩
      · have hcomm (u : Module.End R L) (hu : u.comp H.twist = H.twist.comp u) :
            u * H.twist = H.twist * u := hu
        have ha := hcomm d₁ h₁.1
        have hb := hcomm d₂ h₂.1
        change (d₁ * d₂ - d₂ * d₁) * H.twist = H.twist * (d₁ * d₂ - d₂ * d₁)
        rw [sub_mul, mul_sub, mul_assoc, hb, ← mul_assoc, ha, mul_assoc,
          mul_assoc d₂, ha, ← mul_assoc d₂, hb, mul_assoc]
      · have hlie : ∀ u v : Module.End R L, ⁅u, v⁆ = u * v - v * u := fun _ _ ↦ rfl
        rw [hlie d₁ d₂]
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
        have hd₁ := h₁.2
        have hd₂ := h₂.2
        simp only [HomModule.twistPow_zero, LinearMap.id_apply] at hd₁ hd₂
        simp only [HomModule.twistPow_zero, LinearMap.id_apply]
        rw [hd₂ x y, hd₁ x y, map_add, map_add, hd₁ (d₂ x) y, hd₁ x (d₂ y),
          hd₂ (d₁ x) y, hd₂ x (d₁ y)]
        abel }

@[simp, grind =]
theorem mem_derivationLieSubalgebra_iff (H : LeftHomLeibnizAlgebra R L) (d : Module.End R L) :
    d ∈ H.derivationLieSubalgebra ↔ H.IsAlphaPowDerivation 0 d := by
  simp [derivationLieSubalgebra]

/-- A left Hom-Leibniz algebra is *characteristically nilpotent* if `Der_{α^0}(H)` is a nilpotent
Lie algebra. -/
@[expose] def IsCharNilpotent (H : LeftHomLeibnizAlgebra R L) : Prop :=
  LieRing.IsNilpotent H.derivationLieSubalgebra

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsCharNilpotent`. -/
theorem isCharNilpotent_def (H : LeftHomLeibnizAlgebra R L) :
    H.IsCharNilpotent = LieRing.IsNilpotent H.derivationLieSubalgebra := rfl

end DerivationLieSubalgebra

/-- A two-sided Hom-Leibniz ideal of `H` is an `R`-submodule invariant under `H.twist` and closed
under left and right brackets with arbitrary elements of `L`. -/
@[ext]
structure Ideal (H : LeftHomLeibnizAlgebra R L) extends Submodule R L where
  /-- Stability under `H.twist`. -/
  twist_mem' : ∀ ⦃x : L⦄, x ∈ carrier → H.twist x ∈ carrier
  /-- Left absorption: `[I, L] ⊆ I`. -/
  bracket_mem_left' : ∀ ⦃x y : L⦄, x ∈ carrier → H.bracket x y ∈ carrier
  /-- Right absorption: `[L, I] ⊆ I`. -/
  bracket_mem_right' : ∀ ⦃x y : L⦄, y ∈ carrier → H.bracket x y ∈ carrier

namespace Ideal

variable {H : LeftHomLeibnizAlgebra R L}

instance instSetLike : SetLike (Ideal H) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

instance instAddSubgroupClass : AddSubgroupClass (Ideal H) L where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

instance instSMulMemClass : SMulMemClass (Ideal H) R L where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

@[simp, grind =]
theorem mem_toSubmodule (I : Ideal H) {x : L} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

/-- Twisting preserves membership in a two-sided Hom-Leibniz ideal. -/
theorem twist_mem (I : Ideal H) {x : L} (hx : x ∈ I) : H.twist x ∈ I := I.twist_mem' hx

/-- Left absorption of brackets into a two-sided Hom-Leibniz ideal. -/
theorem bracket_mem_left (I : Ideal H) {x y : L} (hx : x ∈ I) : H.bracket x y ∈ I :=
  I.bracket_mem_left' hx

/-- Right absorption of brackets into a two-sided Hom-Leibniz ideal. -/
theorem bracket_mem_right (I : Ideal H) {x y : L} (hy : y ∈ I) : H.bracket x y ∈ I :=
  I.bracket_mem_right' hy

/-- Induced left Hom-Leibniz algebra structure on a two-sided ideal `I`. -/
def toLeftHomLeibnizAlgebra (I : Ideal H) : LeftHomLeibnizAlgebra R ↥I where
  twist :=
    { toFun := fun x ↦ ⟨H.twist x, I.twist_mem x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  bracket :=
    LinearMap.mk₂ R (fun x y ↦ ⟨H.bracket x y, I.bracket_mem_left x.2⟩)
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
      (fun _ _ _ ↦ Subtype.ext (by simp))
  left_leibniz' x y z := Subtype.ext (H.left_leibniz x y z)

@[simp, grind =]
theorem coe_toLeftHomLeibnizAlgebra_twist (I : Ideal H) (x : I) :
    ((I.toLeftHomLeibnizAlgebra.twist x : I) : L) = H.twist x := by
  simp [toLeftHomLeibnizAlgebra]

@[simp, grind =]
theorem coe_toLeftHomLeibnizAlgebra_bracket (I : Ideal H) (x y : I) :
    ((I.toLeftHomLeibnizAlgebra.bracket x y : I) : L) = H.bracket x y := by
  simp [toLeftHomLeibnizAlgebra]

end Ideal

/-- A left Hom-Leibniz algebra is *indecomposable* if it is nontrivial and cannot be written as a
direct sum of two nontrivial two-sided Hom-Leibniz ideals. -/
@[expose] def IsIndecomposable (H : LeftHomLeibnizAlgebra R L) : Prop :=
  Nontrivial L ∧
    ∀ I J : Ideal H, I.toSubmodule ⊔ J.toSubmodule = ⊤ → Disjoint I.toSubmodule J.toSubmodule →
      I.toSubmodule = ⊥ ∨ J.toSubmodule = ⊥

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsIndecomposable`. -/
theorem isIndecomposable_def (H : LeftHomLeibnizAlgebra R L) :
    H.IsIndecomposable =
      (Nontrivial L ∧
        ∀ I J : Ideal H,
          I.toSubmodule ⊔ J.toSubmodule = ⊤ → Disjoint I.toSubmodule J.toSubmodule →
            I.toSubmodule = ⊥ ∨ J.toSubmodule = ⊥) :=
  rfl

/-- Direct smallness of the `α^0`-centroid: `Γ_{α^0}(H) ⊆ ZDer_{α^0}(H) + R · id`. -/
@[expose] def HasDirectSmallCentroid (H : LeftHomLeibnizAlgebra R L) : Prop :=
  H.alphaPowCentroidSubmodule 0 ≤
    H.alphaPowCentralDerivationSubmodule 0 ⊔ Submodule.span R {LinearMap.id}

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.HasDirectSmallCentroid`. -/
theorem hasDirectSmallCentroid_def (H : LeftHomLeibnizAlgebra R L) :
    H.HasDirectSmallCentroid =
      (H.alphaPowCentroidSubmodule 0 ≤
        H.alphaPowCentralDerivationSubmodule 0 ⊔ Submodule.span R {LinearMap.id}) :=
  rfl

/-- A left Hom-Leibniz algebra has a *small* centroid if it decomposes as a finite internal direct
sum of indecomposable two-sided Hom-Leibniz ideals whose `α^0`-centroids are each generated by
central derivations and scalars. -/
@[expose] def IsSmallCentroid (H : LeftHomLeibnizAlgebra R L) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Ideal H),
    (⨆ i, (I i).toSubmodule) = ⊤ ∧
    iSupIndep (fun i ↦ (I i).toSubmodule) ∧
    ∀ i, (I i).toLeftHomLeibnizAlgebra.IsIndecomposable ∧
      (I i).toLeftHomLeibnizAlgebra.HasDirectSmallCentroid

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsSmallCentroid`. -/
theorem isSmallCentroid_def (H : LeftHomLeibnizAlgebra R L) :
    H.IsSmallCentroid =
      (∃ (n : ℕ) (I : Fin n → Ideal H),
        (⨆ i, (I i).toSubmodule) = ⊤ ∧
        iSupIndep (fun i ↦ (I i).toSubmodule) ∧
        ∀ i, (I i).toLeftHomLeibnizAlgebra.IsIndecomposable ∧
          (I i).toLeftHomLeibnizAlgebra.HasDirectSmallCentroid) :=
  rfl

/-- For an indecomposable algebra, `IsSmallCentroid` is equivalent to `HasDirectSmallCentroid`. -/
theorem isSmallCentroid_iff_of_isIndecomposable {H : LeftHomLeibnizAlgebra R L}
    (hInd : H.IsIndecomposable) : H.IsSmallCentroid ↔ H.HasDirectSmallCentroid := by
  refine ⟨fun ⟨n, I, hsup, hindep, hfac⟩ ↦ ?_, fun hsmall ↦ ?_⟩
  · have hnt := hInd.1
    have hex : ∃ i, (I i).toSubmodule = ⊤ := by
      by_contra hnone
      have hne_top : ∀ i, (I i).toSubmodule ≠ ⊤ := fun i hi ↦ hnone ⟨i, hi⟩
      have hne_zero : ∀ i, (I i).toSubmodule ≠ ⊥ := fun i hi ↦ by
        have hnt_i : Nontrivial ↥(I i) := (hfac i).1.1
        have hsub : Subsingleton ↥(I i) :=
          ⟨fun a b ↦ Subtype.ext <| by
            have ha : (a : L) ∈ (⊥ : Submodule R L) := hi ▸ a.2
            have hb : (b : L) ∈ (⊥ : Submodule R L) := hi ▸ b.2
            rw [Submodule.mem_bot] at ha hb; rw [ha, hb]⟩
        exact @false_of_nontrivial_of_subsingleton ↥(I i) hnt_i hsub
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp at hsup
      · let i0 : Fin n := ⟨0, hpos⟩
        let rest : Submodule R L := ⨆ j : {j : Fin n // j ≠ i0}, (I j.1).toSubmodule
        have hcompl : (I i0).toSubmodule ⊔ rest = ⊤ := by
          rw [← hsup, eq_comm]
          refine le_antisymm ?_ ?_
          · refine iSup_le fun j ↦ ?_
            by_cases hj : j = i0
            · subst hj; exact le_sup_left
            · exact le_sup_of_le_right (le_iSup (fun k : {k : Fin n // k ≠ i0} ↦
                (I k.1).toSubmodule) ⟨j, hj⟩)
          · exact sup_le (le_iSup (fun j ↦ (I j).toSubmodule) i0)
              (iSup_le fun j ↦ le_iSup (fun k ↦ (I k).toSubmodule) j.1)
        have hdisj : Disjoint (I i0).toSubmodule rest := by
          have hd := hindep.disjoint_biSup (x := i0) (y := {j : Fin n | j ≠ i0}) (by simp)
          refine hd.mono_right (iSup_le fun j ↦ ?_)
          exact le_iSup_of_le j.1 (le_iSup_of_le j.2 le_rfl)
        let J : Ideal H :=
          { toSubmodule := rest
            twist_mem' := fun {x} hx ↦
              (show rest ≤ rest.comap H.twist from
                iSup_le fun j _ hz ↦ Submodule.mem_iSup_of_mem j ((I j.1).twist_mem hz)) hx
            bracket_mem_left' := fun {x y} hx ↦
              (show rest ≤ rest.comap (H.bracket.flip y) from
                iSup_le fun j _ hz ↦
                  Submodule.mem_iSup_of_mem j ((I j.1).bracket_mem_left hz)) hx
            bracket_mem_right' := fun {x y} hy ↦
              (show rest ≤ rest.comap (H.bracket x) from
                iSup_le fun j _ hz ↦
                  Submodule.mem_iSup_of_mem j ((I j.1).bracket_mem_right hz)) hy }
        rcases hInd.2 (I i0) J hcompl hdisj with h0 | hJ
        · exact hne_zero i0 h0
        · have hi0_top : (I i0).toSubmodule = ⊤ := by
            have h := hcompl
            change (I i0).toSubmodule ⊔ J.toSubmodule = ⊤ at h
            rw [hJ, sup_bot_eq] at h
            exact h
          exact hne_top i0 hi0_top
    rcases hex with ⟨i, hi⟩
    have hmem : ∀ x : L, x ∈ I i := fun x ↦ (I i).mem_toSubmodule.mp (hi ▸ Submodule.mem_top)
    have hsmall_i := (hfac i).2
    intro d hd
    have hd' : d ∈ H.alphaPowCentroidSubmodule 0 := hd
    let dI : Module.End R ↥(I i) :=
      { toFun := fun x ↦ ⟨d x, hmem (d x)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    have hdI_mem : dI ∈ (I i).toLeftHomLeibnizAlgebra.alphaPowCentroidSubmodule 0 := by
      rw [mem_alphaPowCentroidSubmodule_iff] at hd' ⊢
      refine ⟨LinearMap.ext fun x ↦ Subtype.ext ?_, fun x y ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
      · exact LinearMap.congr_fun hd'.1 x
      · exact (hd'.2 x y).1
      · exact (hd'.2 x y).2
    have hsplit := hsmall_i hdI_mem
    rw [Submodule.mem_sup] at hsplit
    rcases hsplit with ⟨z, hz, s, hs, hzs⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨c, rfl⟩
    let zL : Module.End R L :=
      { toFun := fun x ↦ (z ⟨x, hmem x⟩ : L)
        map_add' := fun x y ↦ by
          have hadd : (⟨x + y, hmem (x + y)⟩ : ↥(I i)) =
              ⟨x, hmem x⟩ + ⟨y, hmem y⟩ := rfl
          rw [hadd, map_add]; rfl
        map_smul' := fun r x ↦ by
          have hsmul : (⟨r • x, hmem (r • x)⟩ : ↥(I i)) =
              r • ⟨x, hmem x⟩ := rfl
          rw [hsmul, map_smul]; rfl }
    have hzL : zL ∈ H.alphaPowCentralDerivationSubmodule 0 := by
      rw [mem_alphaPowCentralDerivationSubmodule_iff] at hz ⊢
      refine ⟨LinearMap.ext fun x ↦ ?_, fun x y ↦ ?_⟩
      · exact congrArg Subtype.val (LinearMap.congr_fun hz.1 ⟨x, hmem x⟩)
      · have hzxy := hz.2 ⟨x, hmem x⟩ ⟨y, hmem y⟩
        exact ⟨congrArg Subtype.val hzxy.1, congrArg Subtype.val hzxy.2.1,
          congrArg Subtype.val hzxy.2.2⟩
    refine Submodule.mem_sup.mpr ⟨zL, hzL, c • LinearMap.id,
      Submodule.smul_mem _ c (Submodule.subset_span rfl), LinearMap.ext fun x ↦ ?_⟩
    have hx := congrArg Subtype.val (LinearMap.congr_fun hzs ⟨x, hmem x⟩)
    simpa [zL, dI] using hx
  · let topIdeal : Ideal H :=
      { toSubmodule := ⊤
        twist_mem' := fun _ _ ↦ trivial
        bracket_mem_left' := fun _ _ _ ↦ trivial
        bracket_mem_right' := fun _ _ _ ↦ trivial }
    refine ⟨1, fun _ ↦ topIdeal, ?_, ?_, fun _ ↦ ?_⟩
    · simp [topIdeal]
    · intro i s _ hs
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hs.trans (by simp [Fin.eq_zero])
    · let eTop : ↥topIdeal ≃ₗ[R] L :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hnt : Nontrivial ↥topIdeal :=
        @Equiv.nontrivial ↥topIdeal L eTop.toEquiv hInd.1
      refine ⟨⟨hnt, fun A B hAB hdisj ↦ ?_⟩, ?_⟩
      · let A' : Ideal H :=
          { toSubmodule := A.toSubmodule.map eTop.toLinearMap
            twist_mem' := fun {x} hx ↦ by
              rcases hx with ⟨a, ha, rfl⟩
              exact ⟨⟨H.twist a, trivial⟩, A.twist_mem ha, rfl⟩
            bracket_mem_left' := fun {x y} hx ↦ by
              rcases hx with ⟨a, ha, rfl⟩
              exact ⟨⟨H.bracket a y, trivial⟩, A.bracket_mem_left (y := ⟨y, trivial⟩) ha, rfl⟩
            bracket_mem_right' := fun {x y} hy ↦ by
              rcases hy with ⟨b, hb, rfl⟩
              exact ⟨⟨H.bracket x b, trivial⟩, A.bracket_mem_right (x := ⟨x, trivial⟩) hb, rfl⟩ }
        let B' : Ideal H :=
          { toSubmodule := B.toSubmodule.map eTop.toLinearMap
            twist_mem' := fun {x} hx ↦ by
              rcases hx with ⟨b, hb, rfl⟩
              exact ⟨⟨H.twist b, trivial⟩, B.twist_mem hb, rfl⟩
            bracket_mem_left' := fun {x y} hx ↦ by
              rcases hx with ⟨b, hb, rfl⟩
              exact ⟨⟨H.bracket b y, trivial⟩, B.bracket_mem_left (y := ⟨y, trivial⟩) hb, rfl⟩
            bracket_mem_right' := fun {x y} hy ↦ by
              rcases hy with ⟨b, hb, rfl⟩
              exact ⟨⟨H.bracket x b, trivial⟩, B.bracket_mem_right (x := ⟨x, trivial⟩) hb, rfl⟩ }
        have hAB' : A'.toSubmodule ⊔ B'.toSubmodule = ⊤ := by
          rw [eq_top_iff]; intro x _
          have hx : (⟨x, trivial⟩ : ↥topIdeal) ∈ A.toSubmodule ⊔ B.toSubmodule := by
            rw [hAB]; trivial
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
          exact Submodule.mem_sup.mpr ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩,
            congrArg Subtype.val hab⟩
        have hdisj' : Disjoint A'.toSubmodule B'.toSubmodule := by
          rw [Submodule.disjoint_def]; intro x hxA hxB
          rcases hxA with ⟨a, ha, rfl⟩
          rcases hxB with ⟨b, hb, hab⟩
          have hab' : b = a := Subtype.ext hab
          subst hab'
          have := (Submodule.disjoint_def.mp hdisj) b ha hb
          exact congrArg Subtype.val this
        rcases hInd.2 A' B' hAB' hdisj' with hA0 | hB0
        · left; rw [eq_bot_iff]; intro a ha
          have : (a : L) ∈ A'.toSubmodule := ⟨a, ha, rfl⟩
          rw [hA0, Submodule.mem_bot] at this
          rw [Submodule.mem_bot]
          exact Subtype.ext this
        · right; rw [eq_bot_iff]; intro b hb
          have : (b : L) ∈ B'.toSubmodule := ⟨b, hb, rfl⟩
          rw [hB0, Submodule.mem_bot] at this
          rw [Submodule.mem_bot]
          exact Subtype.ext this
      · intro d hd
        let dL : Module.End R L :=
          { toFun := fun x ↦ (d ⟨x, trivial⟩ : L)
            map_add' := fun x y ↦ by
              change ((d (⟨x, trivial⟩ + ⟨y, trivial⟩) : ↥topIdeal) : L) = _; simp
            map_smul' := fun r x ↦ by
              change ((d (r • ⟨x, trivial⟩) : ↥topIdeal) : L) = _; simp }
        have hdL : dL ∈ H.alphaPowCentroidSubmodule 0 := by
          rw [mem_alphaPowCentroidSubmodule_iff] at hd ⊢
          refine ⟨LinearMap.ext fun x ↦ ?_, fun x y ↦ ⟨?_, ?_⟩⟩
          · exact congrArg Subtype.val (LinearMap.congr_fun hd.1 ⟨x, trivial⟩)
          · exact congrArg Subtype.val (hd.2 ⟨x, trivial⟩ ⟨y, trivial⟩).1
          · exact congrArg Subtype.val (hd.2 ⟨x, trivial⟩ ⟨y, trivial⟩).2
        have hsp := hsmall hdL
        rw [Submodule.mem_sup] at hsp
        rcases hsp with ⟨z, hz, s, hs, hzs⟩
        rw [Submodule.mem_span_singleton] at hs
        rcases hs with ⟨c, rfl⟩
        let zI : Module.End R ↥topIdeal :=
          { toFun := fun x ↦ ⟨z x, trivial⟩
            map_add' := fun _ _ ↦ Subtype.ext (by simp)
            map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
        have hzI : zI ∈ topIdeal.toLeftHomLeibnizAlgebra.alphaPowCentralDerivationSubmodule 0 := by
          rw [mem_alphaPowCentralDerivationSubmodule_iff] at hz ⊢
          refine ⟨LinearMap.ext fun x ↦ Subtype.ext ?_, fun x y ↦ ⟨Subtype.ext ?_, Subtype.ext ?_,
            Subtype.ext ?_⟩⟩
          · exact LinearMap.congr_fun hz.1 x
          · exact (hz.2 x y).1
          · exact (hz.2 x y).2.1
          · exact (hz.2 x y).2.2
        refine Submodule.mem_sup.mpr ⟨zI, hzI, c • LinearMap.id,
          Submodule.smul_mem _ c (Submodule.subset_span rfl), LinearMap.ext fun x ↦ Subtype.ext ?_⟩
        exact LinearMap.congr_fun hzs x

end LeftHomLeibnizAlgebra
