module

public import PaperLib.LinearAlgebra.SymmetricAlgebra.SignedConcentrated
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Basic
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Canonical Even–Odd Graded and Ordinary Tensor Splitting of `SignedSym`

This module develops (proved unconditionally under standard Lean axioms) the collapse of
Koszul-signed graded tensor products when the left factor vanishes in all odd degrees, the
canonical parity submodule splitting `V ≃ V_ev × V_odd` of an arbitrary internally `ℤ`-graded
`R`-module `(V, G)`, and the resulting canonical even–odd tensor factorizations of
`TauCeti.SignedSym G` over arbitrary commutative rings:

1. **Graded tensor product collapse when the left factor has no odd pieces**:
   `PaperLib.gradedTensorEquivTensorOfOddEqBot` identifies `𝒜 ᵍ⊗[R] ℬ` with `A ⊗[R] B` whenever
   `∀ p : ℤ, Odd p → 𝒜 p = ⊥`.
2. **Canonical even–odd submodule decomposition and tensor factorizations**: decomposing any `G`
   into `evenSubmodule G` and `oddSubmodule G` with restricted gradings `evenGrading G` and
   `oddGrading G` yields the degree-preserving equivalence
   `PaperLib.SignedSym.evenOddGradedTensorEquiv`, the ordinary tensor factorization
   `PaperLib.SignedSym.evenOddTensorEquiv`, the characteristic-free symmetric tensor splitting
   `PaperLib.SignedSym.evenOddSymTensorEquiv`, and the symmetric–exterior splitting
   `PaperLib.SignedSym.evenOddSymExteriorEquiv` under `Invertible (2 : R)`.

## Main definitions

* `PaperLib.gradedTensorToTensorOfOddEqBot`, `PaperLib.tensorToGradedTensorOfOddEqBot`,
  `PaperLib.gradedTensorEquivTensorOfOddEqBot`: Koszul-to-ordinary tensor product equivalence when
  the left factor vanishes in odd degrees.
* `PaperLib.SignedSym.evenSubmodule`, `PaperLib.SignedSym.oddSubmodule`,
  `PaperLib.SignedSym.evenGrading`, `PaperLib.SignedSym.oddGrading`,
  `PaperLib.SignedSym.paritySplitLinearEquiv`: canonical parity submodule splitting.
* `PaperLib.SignedSym.evenOddGradedTensorEquiv`, `PaperLib.SignedSym.evenOddTensorEquiv`,
  `PaperLib.SignedSym.evenOddSymTensorEquiv`, `PaperLib.SignedSym.evenOddSymExteriorEquiv`:
  even–odd graded, ordinary, symmetric–signed, and symmetric–exterior tensor factorizations.

## Main results

* `PaperLib.gradedTensorEquivTensorOfOddEqBot_tmul`,
  `PaperLib.gradedTensorEquivTensorOfOddEqBot_symm_tmul`.
* `PaperLib.SignedSym.evenSubmodule_eq_iSup`, `PaperLib.SignedSym.oddSubmodule_eq_iSup`,
  `PaperLib.SignedSym.evenGrading_piece_of_odd`, `PaperLib.SignedSym.oddGrading_piece_of_even`,
  `PaperLib.SignedSym.isHomogeneous_paritySplitLinearEquiv`.
* `PaperLib.SignedSym.evenOddGradedTensorEquiv_mem_iff`,
  `PaperLib.SignedSym.signedSymPiece_evenGrading_of_odd`,
  `PaperLib.SignedSym.evenOddTensorEquiv_generator_even`,
  `PaperLib.SignedSym.evenOddTensorEquiv_generator_odd`,
  `PaperLib.SignedSym.evenOddSymTensorEquiv_generator`,
  `PaperLib.SignedSym.evenOddSymExteriorEquiv_generator`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, New York,
  doi:10.1007/978-1-4612-5350-1.

## Tags

signed symmetric algebra, parity splitting, graded tensor product, symmetric algebra,
exterior algebra
-/

public section

open scoped TensorProduct

namespace PaperLib

open TauCeti

/-! ### 1. Graded tensor product collapse when the left factor has no odd pieces -/

section GradedTensorOfOddEqBot

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- When a `ℤ`-graded `R`-algebra `𝒜` vanishes in all odd degrees (`∀ p : ℤ, Odd p → 𝒜 p = ⊥`),
the Koszul sign in `𝒜 ᵍ⊗[R] ℬ` is identically `+1`, yielding `(𝒜 ᵍ⊗[R] ℬ) →ₐ[R] A ⊗[R] B`. -/
noncomputable def gradedTensorToTensorOfOddEqBot (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    (𝒜 ᵍ⊗[R] ℬ) →ₐ[R] A ⊗[R] B :=
  GradedTensorProduct.lift 𝒜 ℬ Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight fun i j a _ ↦ by
      rcases Int.even_or_odd i with hi | hi
      · have hpow : (-1 : ℤˣ) ^ (j * i) = 1 := by
          rw [← Int.negOnePow_def, Int.negOnePow_even _ (hi.mul_left j)]
        rw [hpow, one_smul]
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      · simp [(Submodule.eq_bot_iff _).mp (heven i hi) a.1 a.2]

/-- Explicit definition of `PaperLib.gradedTensorToTensorOfOddEqBot`. -/
theorem gradedTensorToTensorOfOddEqBot_def (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    gradedTensorToTensorOfOddEqBot 𝒜 ℬ heven =
      GradedTensorProduct.lift 𝒜 ℬ Algebra.TensorProduct.includeLeft
        Algebra.TensorProduct.includeRight (fun i j a _ ↦ by
          rcases Int.even_or_odd i with hi | hi
          · have hpow : (-1 : ℤˣ) ^ (j * i) = 1 := by
              rw [← Int.negOnePow_def, Int.negOnePow_even _ (hi.mul_left j)]
            rw [hpow, one_smul]
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          · simp [(Submodule.eq_bot_iff _).mp (heven i hi) a.1 a.2]) := (rfl)

/-- `gradedTensorToTensorOfOddEqBot 𝒜 ℬ heven` sends `a ᵍ⊗ₜ[R] b` to `a ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem gradedTensorToTensorOfOddEqBot_tmul (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) (a : A) (b : B) :
    gradedTensorToTensorOfOddEqBot 𝒜 ℬ heven (a ᵍ⊗ₜ[R] b) = a ⊗ₜ[R] b := by
  change GradedTensorProduct.lift 𝒜 ℬ Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight _ (a ᵍ⊗ₜ[R] b) = a ⊗ₜ[R] b
  simp

/-- Inverse `R`-algebra morphism `A ⊗[R] B →ₐ[R] 𝒜 ᵍ⊗[R] ℬ` when `𝒜` vanishes in odd degrees. -/
noncomputable def tensorToGradedTensorOfOddEqBot (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    A ⊗[R] B →ₐ[R] 𝒜 ᵍ⊗[R] ℬ :=
  Algebra.TensorProduct.lift (GradedTensorProduct.includeLeft 𝒜 ℬ)
    (GradedTensorProduct.includeRight 𝒜 ℬ) fun a b ↦ by
      change a ᵍ⊗ₜ[R] (1 : B) * (1 : A) ᵍ⊗ₜ[R] b = (1 : A) ᵍ⊗ₜ[R] b * a ᵍ⊗ₜ[R] (1 : B)
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous p a =>
        induction b using DirectSum.Decomposition.inductionOn ℬ with
        | zero => simp
        | @homogeneous q b =>
          rcases Int.even_or_odd p with hp | hp
          · rw [gradedTensor_tmul_one_mul_one_tmul_comm a.2 b.2, ← Int.negOnePow_def,
              Int.negOnePow_even _ (hp.mul_right q), one_smul]
          · simp [(Submodule.eq_bot_iff _).mp (heven p hp) a.1 a.2]
        | add b₁ b₂ hb₁ hb₂ => simp [gradedTensor_tmul_add, mul_add, add_mul, hb₁, hb₂]
      | add a₁ a₂ ha₁ ha₂ => simp [gradedTensor_add_tmul, add_mul, mul_add, ha₁, ha₂]

/-- Explicit definition of `PaperLib.tensorToGradedTensorOfOddEqBot`. -/
theorem tensorToGradedTensorOfOddEqBot_def (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    tensorToGradedTensorOfOddEqBot 𝒜 ℬ heven =
      Algebra.TensorProduct.lift (GradedTensorProduct.includeLeft 𝒜 ℬ)
        (GradedTensorProduct.includeRight 𝒜 ℬ) (fun a b ↦ by
          change a ᵍ⊗ₜ[R] (1 : B) * (1 : A) ᵍ⊗ₜ[R] b = (1 : A) ᵍ⊗ₜ[R] b * a ᵍ⊗ₜ[R] (1 : B)
          induction a using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | @homogeneous p a =>
            induction b using DirectSum.Decomposition.inductionOn ℬ with
            | zero => simp
            | @homogeneous q b =>
              rcases Int.even_or_odd p with hp | hp
              · rw [gradedTensor_tmul_one_mul_one_tmul_comm a.2 b.2, ← Int.negOnePow_def,
                  Int.negOnePow_even _ (hp.mul_right q), one_smul]
              · simp [(Submodule.eq_bot_iff _).mp (heven p hp) a.1 a.2]
            | add b₁ b₂ hb₁ hb₂ => simp [gradedTensor_tmul_add, mul_add, add_mul, hb₁, hb₂]
          | add a₁ a₂ ha₁ ha₂ => simp [gradedTensor_add_tmul, add_mul, mul_add, ha₁, ha₂]) := (rfl)

/-- `tensorToGradedTensorOfOddEqBot 𝒜 ℬ heven` sends `a ⊗ₜ[R] b` to `a ᵍ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem tensorToGradedTensorOfOddEqBot_tmul (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) (a : A) (b : B) :
    tensorToGradedTensorOfOddEqBot 𝒜 ℬ heven (a ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] b := by
  change Algebra.TensorProduct.lift (GradedTensorProduct.includeLeft 𝒜 ℬ)
    (GradedTensorProduct.includeRight 𝒜 ℬ) _ (a ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] b
  simp [GradedTensorProduct.tmul_one_mul_one_tmul]

/-- **Koszul-to-Ordinary Tensor Product Isomorphism**: when `𝒜 p = ⊥` for all odd `p : ℤ`, the
Koszul-signed graded tensor product `𝒜 ᵍ⊗[R] ℬ` is canonically isomorphic as an `R`-algebra to the
ordinary algebra tensor product `A ⊗[R] B`. -/
noncomputable def gradedTensorEquivTensorOfOddEqBot (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    (𝒜 ᵍ⊗[R] ℬ) ≃ₐ[R] A ⊗[R] B :=
  AlgEquiv.ofAlgHom (gradedTensorToTensorOfOddEqBot 𝒜 ℬ heven)
    (tensorToGradedTensorOfOddEqBot 𝒜 ℬ heven)
    (Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by simp) (AlgHom.ext fun b ↦ by simp))
    (GradedTensorProduct.algHom_ext 𝒜 ℬ (AlgHom.ext fun a ↦ by simp) (AlgHom.ext fun b ↦ by simp))

/-- Explicit definition of `(PaperLib.gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven).toAlgHom`. -/
theorem gradedTensorEquivTensorOfOddEqBot_def (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) :
    (gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven).toAlgHom =
      gradedTensorToTensorOfOddEqBot 𝒜 ℬ heven := (rfl)

/-- `gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven` sends `a ᵍ⊗ₜ[R] b` to `a ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem gradedTensorEquivTensorOfOddEqBot_tmul (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) (a : A) (b : B) :
    gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven (a ᵍ⊗ₜ[R] b) = a ⊗ₜ[R] b :=
  gradedTensorToTensorOfOddEqBot_tmul 𝒜 ℬ heven a b

/-- The inverse `(gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven).symm` sends `a ⊗ₜ[R] b` to
`a ᵍ⊗ₜ[R] b`. -/
@[simp, grind =]
theorem gradedTensorEquivTensorOfOddEqBot_symm_tmul (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (heven : ∀ p : ℤ, Odd p → 𝒜 p = ⊥) (a : A) (b : B) :
    (gradedTensorEquivTensorOfOddEqBot 𝒜 ℬ heven).symm (a ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] b :=
  tensorToGradedTensorOfOddEqBot_tmul 𝒜 ℬ heven a b

end GradedTensorOfOddEqBot

/-! ### 2. Canonical even–odd submodule decomposition and tensor factorizations -/

namespace SignedSym

open TauCeti.SignedSym
open PaperLib.SignedSym

section EvenOddSplitting

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The even parity submodule `V_ev = ⨁_{k ∈ ℤ} V_{2k}` of `(V, G)`. -/
def evenSubmodule (G : InternalGrading R V ℤ) : Submodule R V :=
  parityGrading G.piece 0

/-- Explicit definition of `PaperLib.SignedSym.evenSubmodule`. -/
theorem evenSubmodule_def (G : InternalGrading R V ℤ) :
    evenSubmodule G = parityGrading G.piece 0 := (rfl)

/-- `evenSubmodule G` is the supremum of all even-degree pieces `G.piece (2 * k)`. -/
theorem evenSubmodule_eq_iSup (G : InternalGrading R V ℤ) :
    evenSubmodule G = ⨆ k : ℤ, G.piece (2 * k) :=
  parityGrading_zero G.piece

/-- The odd parity submodule `V_odd = ⨁_{k ∈ ℤ} V_{2k + 1}` of `(V, G)`. -/
def oddSubmodule (G : InternalGrading R V ℤ) : Submodule R V :=
  parityGrading G.piece 1

/-- Explicit definition of `PaperLib.SignedSym.oddSubmodule`. -/
theorem oddSubmodule_def (G : InternalGrading R V ℤ) :
    oddSubmodule G = parityGrading G.piece 1 := (rfl)

/-- `oddSubmodule G` is the supremum of all odd-degree pieces `G.piece (2 * k + 1)`. -/
theorem oddSubmodule_eq_iSup (G : InternalGrading R V ℤ) :
    oddSubmodule G = ⨆ k : ℤ, G.piece (2 * k + 1) :=
  parityGrading_one G.piece

/-- Every homogeneous element of even degree `p` belongs to `evenSubmodule G`. -/
theorem mem_evenSubmodule_of_mem_piece (G : InternalGrading R V ℤ) {p : ℤ} (hp : Even p) {x : V}
    (hx : x ∈ G.piece p) : x ∈ evenSubmodule G := by
  obtain ⟨k, rfl⟩ := hp
  have hp0 : ((k + k : ℤ) : ZMod 2) = 0 := by rw [← two_mul]; push_cast; simp [CharP.ofNat_eq_zero]
  have hmem := mem_parityGrading_of_mem hx
  rwa [evenSubmodule_def, ← hp0]

/-- Every homogeneous element of odd degree `p` belongs to `oddSubmodule G`. -/
theorem mem_oddSubmodule_of_mem_piece (G : InternalGrading R V ℤ) {p : ℤ} (hp : Odd p) {x : V}
    (hx : x ∈ G.piece p) : x ∈ oddSubmodule G := by
  obtain ⟨k, rfl⟩ := hp
  have hp1 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by push_cast; simp [CharP.ofNat_eq_zero]
  have hmem := mem_parityGrading_of_mem hx
  rwa [oddSubmodule_def, ← hp1]

private theorem isHomogeneous_parityGrading (G : InternalGrading R V ℤ) (i : ZMod 2) :
    DirectSum.SetLike.IsHomogeneous G.piece (parityGrading G.piece i) := by
  intro q x hx
  by_cases hq : (q : ZMod 2) = i
  · exact hq ▸ mem_parityGrading_of_mem (DirectSum.decompose G.piece x q).2
  · rw [(mem_coarsenGrading_iff G.piece (Int.castAddHom (ZMod 2))).mp hx q hq]; exact zero_mem _

/-- `evenSubmodule G` is a `G`-homogeneous submodule of `V`. -/
theorem isHomogeneous_evenSubmodule (G : InternalGrading R V ℤ) :
    DirectSum.SetLike.IsHomogeneous G.piece (evenSubmodule G) :=
  isHomogeneous_parityGrading G 0

/-- `oddSubmodule G` is a `G`-homogeneous submodule of `V`. -/
theorem isHomogeneous_oddSubmodule (G : InternalGrading R V ℤ) :
    DirectSum.SetLike.IsHomogeneous G.piece (oddSubmodule G) :=
  isHomogeneous_parityGrading G 1

/-- The restricted internal `ℤ`-grading `G_ev` on `evenSubmodule G`. -/
noncomputable def evenGrading (G : InternalGrading R V ℤ) :
    InternalGrading R (evenSubmodule G) ℤ :=
  G.submodule (evenSubmodule G) (isHomogeneous_evenSubmodule G)

/-- Explicit definition of `PaperLib.SignedSym.evenGrading`. -/
theorem evenGrading_def (G : InternalGrading R V ℤ) :
    evenGrading G = G.submodule (evenSubmodule G) (isHomogeneous_evenSubmodule G) := (rfl)

/-- An element `u : evenSubmodule G` lies in `(evenGrading G).piece p` if and only if
`(u : V) ∈ G.piece p`. -/
@[simp, grind =]
theorem mem_evenGrading_piece_iff (G : InternalGrading R V ℤ) {p : ℤ} {u : evenSubmodule G} :
    u ∈ (evenGrading G).piece p ↔ (u : V) ∈ G.piece p :=
  G.mem_submodule_piece (evenSubmodule G) (isHomogeneous_evenSubmodule G)

/-- The restricted internal `ℤ`-grading `G_odd` on `oddSubmodule G`. -/
noncomputable def oddGrading (G : InternalGrading R V ℤ) :
    InternalGrading R (oddSubmodule G) ℤ :=
  G.submodule (oddSubmodule G) (isHomogeneous_oddSubmodule G)

/-- Explicit definition of `PaperLib.SignedSym.oddGrading`. -/
theorem oddGrading_def (G : InternalGrading R V ℤ) :
    oddGrading G = G.submodule (oddSubmodule G) (isHomogeneous_oddSubmodule G) := (rfl)

/-- An element `w : oddSubmodule G` lies in `(oddGrading G).piece p` if and only if
`(w : V) ∈ G.piece p`. -/
@[simp, grind =]
theorem mem_oddGrading_piece_iff (G : InternalGrading R V ℤ) {p : ℤ} {w : oddSubmodule G} :
    w ∈ (oddGrading G).piece p ↔ (w : V) ∈ G.piece p :=
  G.mem_submodule_piece (oddSubmodule G) (isHomogeneous_oddSubmodule G)

/-- `evenGrading G` vanishes in every odd degree `p : ℤ`. -/
theorem evenGrading_piece_of_odd (G : InternalGrading R V ℤ) {p : ℤ} (hp : Odd p) :
    (evenGrading G).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hxp; rw [mem_evenGrading_piece_iff] at hxp
  have hp1 : (p : ZMod 2) = 1 := by obtain ⟨k, rfl⟩ := hp; push_cast; simp [CharP.ofNat_eq_zero]
  have hp0 : (p : ZMod 2) ≠ 0 := by rw [hp1]; decide
  have hx0 : (DirectSum.decompose G.piece x p : V) = 0 :=
    (mem_coarsenGrading_iff G.piece (Int.castAddHom (ZMod 2))).mp hx p hp0
  exact Subtype.ext ((DirectSum.decompose_of_mem_same G.piece hxp).symm.trans hx0)

/-- `oddGrading G` vanishes in every even degree `p : ℤ`. -/
theorem oddGrading_piece_of_even (G : InternalGrading R V ℤ) {p : ℤ} (hp : Even p) :
    (oddGrading G).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hxp; rw [mem_oddGrading_piece_iff] at hxp
  have hp0 : (p : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := hp; rw [← two_mul]; push_cast; simp [CharP.ofNat_eq_zero]
  have hp1 : (p : ZMod 2) ≠ 1 := by rw [hp0]; decide
  have hx0 : (DirectSum.decompose G.piece x p : V) = 0 :=
    (mem_coarsenGrading_iff G.piece (Int.castAddHom (ZMod 2))).mp hx p hp1
  exact Subtype.ext ((DirectSum.decompose_of_mem_same G.piece hxp).symm.trans hx0)

private theorem decompose_parity_zero_add_one (G : InternalGrading R V ℤ) (x : V) :
    (DirectSum.decompose (parityGrading G.piece) x 0 : V) +
      (DirectSum.decompose (parityGrading G.piece) x 1 : V) = x := by
  induction x using DirectSum.Decomposition.inductionOn (parityGrading G.piece) with
  | zero => simp
  | @homogeneous i y =>
    rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) i with rfl | rfl
    · rw [DirectSum.decompose_of_mem_same _ y.2,
        DirectSum.decompose_of_mem_ne _ y.2 (by decide), add_zero]
    · rw [DirectSum.decompose_of_mem_ne _ y.2 (by decide),
        DirectSum.decompose_of_mem_same _ y.2, zero_add]
  | add a b ha hb =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.add_apply, Submodule.coe_add, add_add_add_comm, ha, hb]

/-- The canonical `R`-linear parity decomposition equivalence
`V ≃ₗ[R] evenSubmodule G × oddSubmodule G` projecting onto parity-`0` and parity-`1` components,
with inverse `(u, w) ↦ u.1 + w.1`. -/
noncomputable def paritySplitLinearEquiv (G : InternalGrading R V ℤ) :
    V ≃ₗ[R] evenSubmodule G × oddSubmodule G :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      ((DirectSum.component R (ZMod 2) (fun i ↦ parityGrading G.piece i) 0).comp
        (DirectSum.decomposeLinearEquiv (parityGrading G.piece)).toLinearMap)
      ((DirectSum.component R (ZMod 2) (fun i ↦ parityGrading G.piece i) 1).comp
        (DirectSum.decomposeLinearEquiv (parityGrading G.piece)).toLinearMap))
    (LinearMap.coprod (evenSubmodule G).subtype (oddSubmodule G).subtype)
    (LinearMap.ext fun ⟨u, w⟩ ↦ by
      have hu : (u : V) ∈ parityGrading G.piece 0 := u.2
      have hw : (w : V) ∈ parityGrading G.piece 1 := w.2
      apply Prod.ext <;> apply Subtype.ext
      · change (DirectSum.decompose (parityGrading G.piece) ((u : V) + (w : V)) 0 : V) = u
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          DirectSum.decompose_of_mem_same _ hu,
          DirectSum.decompose_of_mem_ne _ hw (by decide), add_zero]
      · change (DirectSum.decompose (parityGrading G.piece) ((u : V) + (w : V)) 1 : V) = w
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
          DirectSum.decompose_of_mem_ne _ hu (by decide),
          DirectSum.decompose_of_mem_same _ hw, zero_add])
    (by exact LinearMap.ext (decompose_parity_zero_add_one G))

/-- The first coordinate of `paritySplitLinearEquiv G x` is the parity-`0` component of `x`. -/
@[simp, grind =]
theorem coe_fst_paritySplitLinearEquiv (G : InternalGrading R V ℤ) (x : V) :
    ((paritySplitLinearEquiv G x).1 : V) = DirectSum.decompose (parityGrading G.piece) x 0 := (rfl)

/-- The second coordinate of `paritySplitLinearEquiv G x` is the parity-`1` component of `x`. -/
@[simp, grind =]
theorem coe_snd_paritySplitLinearEquiv (G : InternalGrading R V ℤ) (x : V) :
    ((paritySplitLinearEquiv G x).2 : V) = DirectSum.decompose (parityGrading G.piece) x 1 := (rfl)

/-- The inverse `(paritySplitLinearEquiv G).symm` adds the even and odd components in `V`. -/
@[simp, grind =]
theorem paritySplitLinearEquiv_symm_apply (G : InternalGrading R V ℤ)
    (z : evenSubmodule G × oddSubmodule G) :
    (paritySplitLinearEquiv G).symm z = (z.1 : V) + (z.2 : V) := (rfl)

/-- `paritySplitLinearEquiv G` maps an even element `u : evenSubmodule G` to `(u, 0)`. -/
@[simp, grind =]
theorem paritySplitLinearEquiv_coe_even (G : InternalGrading R V ℤ) (u : evenSubmodule G) :
    paritySplitLinearEquiv G (u : V) = (u, 0) := by
  have h : (u : V) = (paritySplitLinearEquiv G).symm (u, 0) := by simp
  rw [h, LinearEquiv.apply_symm_apply]

/-- `paritySplitLinearEquiv G` maps an odd element `w : oddSubmodule G` to `(0, w)`. -/
@[simp, grind =]
theorem paritySplitLinearEquiv_coe_odd (G : InternalGrading R V ℤ) (w : oddSubmodule G) :
    paritySplitLinearEquiv G (w : V) = (0, w) := by
  have h : (w : V) = (paritySplitLinearEquiv G).symm (0, w) := by simp
  rw [h, LinearEquiv.apply_symm_apply]

/-- `paritySplitLinearEquiv G` is homogeneous of degree `0` between `G` and
`(evenGrading G).prod (oddGrading G)`. -/
theorem isHomogeneous_paritySplitLinearEquiv (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous (paritySplitLinearEquiv G).toLinearMap G.piece
      ((evenGrading G).prod (oddGrading G)).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
  rw [add_zero, InternalGrading.prod_piece, Submodule.mem_prod, LinearEquiv.coe_toLinearMap,
    mem_evenGrading_piece_iff, mem_oddGrading_piece_iff, coe_fst_paritySplitLinearEquiv,
    coe_snd_paritySplitLinearEquiv]
  rcases Int.even_or_odd p with hp | hp
  · have hpar : x ∈ parityGrading G.piece 0 := mem_evenSubmodule_of_mem_piece G hp hx
    refine ⟨by rwa [DirectSum.decompose_of_mem_same _ hpar], ?_⟩
    rw [DirectSum.decompose_of_mem_ne _ hpar (by decide)]; exact zero_mem _
  · have hpar : x ∈ parityGrading G.piece 1 := mem_oddSubmodule_of_mem_piece G hp hx
    refine ⟨?_, by rwa [DirectSum.decompose_of_mem_same _ hpar]⟩
    rw [DirectSum.decompose_of_mem_ne _ hpar (by decide)]; exact zero_mem _

/-- **Canonical Even–Odd Graded Tensor Splitting**: for every internal `ℤ`-grading `G` of `V`,
`SignedSym G` is canonically isomorphic (preserving total input degree) to the Koszul-signed graded
tensor product `signedSymPiece (evenGrading G) ᵍ⊗[R] signedSymPiece (oddGrading G)`. -/
noncomputable def evenOddGradedTensorEquiv (G : InternalGrading R V ℤ) :
    SignedSym G ≃ₐ[R]
      signedSymPiece (evenGrading G) ᵍ⊗[R] signedSymPiece (oddGrading G) :=
  (congr G ((evenGrading G).prod (oddGrading G)) (paritySplitLinearEquiv G)
    (isHomogeneous_paritySplitLinearEquiv G)).trans (prodEquiv (evenGrading G) (oddGrading G))

/-- Explicit definition of `PaperLib.SignedSym.evenOddGradedTensorEquiv`. -/
theorem evenOddGradedTensorEquiv_def (G : InternalGrading R V ℤ) :
    evenOddGradedTensorEquiv G =
      (congr G ((evenGrading G).prod (oddGrading G)) (paritySplitLinearEquiv G)
        (isHomogeneous_paritySplitLinearEquiv G)).trans
        (prodEquiv (evenGrading G) (oddGrading G)) := (rfl)

/-- `evenOddGradedTensorEquiv G` splits `generator G v` into the sum of its even-part and odd-part
pure graded tensors. -/
@[simp]
theorem evenOddGradedTensorEquiv_generator (G : InternalGrading R V ℤ) (v : V) :
    evenOddGradedTensorEquiv G (generator G v) =
      generator (evenGrading G) (paritySplitLinearEquiv G v).1 ᵍ⊗ₜ[R] 1 +
        1 ᵍ⊗ₜ[R] generator (oddGrading G) (paritySplitLinearEquiv G v).2 := by
  simp [evenOddGradedTensorEquiv]

/-- On an even element `u : evenSubmodule G`, `evenOddGradedTensorEquiv G` sends
`generator G (u : V)` to `generator (evenGrading G) u ᵍ⊗ₜ[R] 1`. -/
@[grind =]
theorem evenOddGradedTensorEquiv_generator_even (G : InternalGrading R V ℤ) (u : evenSubmodule G) :
    evenOddGradedTensorEquiv G (generator G (u : V)) = generator (evenGrading G) u ᵍ⊗ₜ[R] 1 := by
  simp [evenOddGradedTensorEquiv_generator]

/-- On an odd element `w : oddSubmodule G`, `evenOddGradedTensorEquiv G` sends
`generator G (w : V)` to `1 ᵍ⊗ₜ[R] generator (oddGrading G) w`. -/
@[grind =]
theorem evenOddGradedTensorEquiv_generator_odd (G : InternalGrading R V ℤ) (w : oddSubmodule G) :
    evenOddGradedTensorEquiv G (generator G (w : V)) = 1 ᵍ⊗ₜ[R] generator (oddGrading G) w := by
  simp [evenOddGradedTensorEquiv_generator]

/-- The inclusion of `evenSubmodule G` is homogeneous of degree `0` from `evenGrading G` to `G`. -/
theorem isHomogeneous_evenSubmodule_subtype (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous (evenSubmodule G).subtype (evenGrading G).piece G.piece 0 :=
  G.isHomogeneous_subtype (evenSubmodule G) (isHomogeneous_evenSubmodule G)

/-- The inclusion of `oddSubmodule G` is homogeneous of degree `0` from `oddGrading G` to `G`. -/
theorem isHomogeneous_oddSubmodule_subtype (G : InternalGrading R V ℤ) :
    LinearMap.IsHomogeneous (oddSubmodule G).subtype (oddGrading G).piece G.piece 0 :=
  G.isHomogeneous_subtype (oddSubmodule G) (isHomogeneous_oddSubmodule G)

/-- The inverse `(evenOddGradedTensorEquiv G).symm` multiplies the images of `a` and `b` under the
even and odd submodule inclusions. -/
@[simp, grind =]
theorem evenOddGradedTensorEquiv_symm_tmul (G : InternalGrading R V ℤ)
    (a : SignedSym (evenGrading G)) (b : SignedSym (oddGrading G)) :
    (evenOddGradedTensorEquiv G).symm (a ᵍ⊗ₜ[R] b) =
      map (evenGrading G) G (evenSubmodule G).subtype
        (isHomogeneous_evenSubmodule_subtype G) a *
        map (oddGrading G) G (oddSubmodule G).subtype
          (isHomogeneous_oddSubmodule_subtype G) b := by
  rw [evenOddGradedTensorEquiv_def, AlgEquiv.symm_trans_apply, prodEquiv_symm_tmul,
    congr_symm, map_mul]
  congr 1
  · have hcomp : (congr ((evenGrading G).prod (oddGrading G)) G (paritySplitLinearEquiv G).symm
        (isHomogeneous_paritySplitLinearEquiv G).linearEquiv_symm).toAlgHom.comp
          (inl (evenGrading G) (oddGrading G)).toAlgHom =
        map (evenGrading G) G (evenSubmodule G).subtype
          (isHomogeneous_evenSubmodule_subtype G) := hom_ext (evenGrading G) fun u ↦ by
      change congr _ G (paritySplitLinearEquiv G).symm _
        (inl (evenGrading G) (oddGrading G) (generator (evenGrading G) u)) =
        map (evenGrading G) G (evenSubmodule G).subtype
          (isHomogeneous_evenSubmodule_subtype G) (generator (evenGrading G) u)
      simp
    exact AlgHom.congr_fun hcomp a
  · have hcomp : (congr ((evenGrading G).prod (oddGrading G)) G (paritySplitLinearEquiv G).symm
        (isHomogeneous_paritySplitLinearEquiv G).linearEquiv_symm).toAlgHom.comp
          (inr (evenGrading G) (oddGrading G)).toAlgHom =
        map (oddGrading G) G (oddSubmodule G).subtype
          (isHomogeneous_oddSubmodule_subtype G) := hom_ext (oddGrading G) fun w ↦ by
      change congr _ G (paritySplitLinearEquiv G).symm _
        (inr (evenGrading G) (oddGrading G) (generator (oddGrading G) w)) =
        map (oddGrading G) G (oddSubmodule G).subtype
          (isHomogeneous_oddSubmodule_subtype G) (generator (oddGrading G) w)
      simp
    exact AlgHom.congr_fun hcomp b

/-- `evenOddGradedTensorEquiv G` preserves total input degree in all characteristics. -/
theorem evenOddGradedTensorEquiv_mem_iff (G : InternalGrading R V ℤ) {p : ℤ} {a : SignedSym G} :
    evenOddGradedTensorEquiv G a ∈
      gradedTensorGrading (signedSymPiece (evenGrading G)) (signedSymPiece (oddGrading G)) p ↔
      a ∈ signedSymPiece G p := by
  let P := (evenGrading G).prod (oddGrading G)
  let e := paritySplitLinearEquiv G
  let he := isHomogeneous_paritySplitLinearEquiv G
  have hfwd : (congr G P e he).toAlgHom = map G P e.toLinearMap he :=
    hom_ext G fun x ↦ by
      change congr G P e he (generator G x) = map G P e.toLinearMap he (generator G x); simp
  have hrev : (congr P G e.symm he.linearEquiv_symm).toAlgHom =
      map P G e.symm.toLinearMap he.linearEquiv_symm :=
    hom_ext P fun z ↦ by
      change congr P G e.symm he.linearEquiv_symm (generator P z) =
        map P G e.symm.toLinearMap he.linearEquiv_symm (generator P z); simp
  rw [evenOddGradedTensorEquiv_def, AlgEquiv.trans_apply, prodEquiv_mem_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsymm := (isHomogeneous_map P G e.symm.toLinearMap he.linearEquiv_symm).map_mem h
    have hinv : map P G e.symm.toLinearMap he.linearEquiv_symm (congr G P e he a) = a := by
      have h1 := (AlgHom.congr_fun hrev (congr G P e he a)).symm
      change map P G e.symm.toLinearMap he.linearEquiv_symm (congr G P e he a) =
        congr P G e.symm he.linearEquiv_symm (congr G P e he a) at h1
      rw [h1, ← congr_symm G P e he, AlgEquiv.symm_apply_apply]
    change map P G e.symm.toLinearMap he.linearEquiv_symm (congr G P e he a) ∈
      signedSymPiece G (p + 0) at hsymm
    rwa [add_zero, hinv] at hsymm
  · have h1 := (isHomogeneous_map G P e.toLinearMap he).map_mem h
    have h2 : congr G P e he a = map G P e.toLinearMap he a := AlgHom.congr_fun hfwd a
    simpa only [add_zero, AlgHom.toLinearMap_apply, ← h2] using h1

/-- Every odd input-degree piece of `SignedSym (evenGrading G)` vanishes, so its Koszul tensor
product with any `ℤ`-graded `R`-algebra coincides with the ordinary algebra tensor product. -/
theorem signedSymPiece_evenGrading_of_odd (G : InternalGrading R V ℤ) {p : ℤ} (hp : Odd p) :
    signedSymPiece (evenGrading G) p = ⊥ :=
  signedSymPiece_eq_bot_of_odd_piece_eq_bot (evenGrading G)
    (fun _ hq ↦ evenGrading_piece_of_odd G hq) hp

/-- Canonical `R`-algebra isomorphism `SignedSym G ≃ₐ[R] SignedSym (evenGrading G) ⊗[R]
SignedSym (oddGrading G)` with the ordinary algebra tensor product in all characteristics. -/
noncomputable def evenOddTensorEquiv (G : InternalGrading R V ℤ) :
    SignedSym G ≃ₐ[R] SignedSym (evenGrading G) ⊗[R] SignedSym (oddGrading G) :=
  (evenOddGradedTensorEquiv G).trans
    (gradedTensorEquivTensorOfOddEqBot (signedSymPiece (evenGrading G))
      (signedSymPiece (oddGrading G)) fun _ hp ↦ signedSymPiece_evenGrading_of_odd G hp)

/-- Explicit definition of `PaperLib.SignedSym.evenOddTensorEquiv`. -/
theorem evenOddTensorEquiv_def (G : InternalGrading R V ℤ) :
    evenOddTensorEquiv G =
      (evenOddGradedTensorEquiv G).trans
        (gradedTensorEquivTensorOfOddEqBot (signedSymPiece (evenGrading G))
          (signedSymPiece (oddGrading G)) fun _ hp ↦ signedSymPiece_evenGrading_of_odd G hp) :=
  (rfl)

/-- On an even element `u : evenSubmodule G`, `evenOddTensorEquiv G` sends `generator G (u : V)`
to `generator (evenGrading G) u ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem evenOddTensorEquiv_generator_even (G : InternalGrading R V ℤ) (u : evenSubmodule G) :
    evenOddTensorEquiv G (generator G (u : V)) = generator (evenGrading G) u ⊗ₜ[R] 1 := by
  simp [evenOddTensorEquiv]

/-- On an odd element `w : oddSubmodule G`, `evenOddTensorEquiv G` sends `generator G (w : V)` to
`1 ⊗ₜ[R] generator (oddGrading G) w`. -/
@[simp, grind =]
theorem evenOddTensorEquiv_generator_odd (G : InternalGrading R V ℤ) (w : oddSubmodule G) :
    evenOddTensorEquiv G (generator G (w : V)) = 1 ⊗ₜ[R] generator (oddGrading G) w := by
  simp [evenOddTensorEquiv]

/-- **Characteristic-Free Even–Odd Symmetric Tensor Splitting**: for every commutative ring `R` and
every internal `ℤ`-grading `G` on `V`, `SignedSym G` is canonically isomorphic as an `R`-algebra to
`SymmetricAlgebra R (evenSubmodule G) ⊗[R] SignedSym (oddGrading G)`. -/
noncomputable def evenOddSymTensorEquiv (G : InternalGrading R V ℤ) :
    SignedSym G ≃ₐ[R] SymmetricAlgebra R (evenSubmodule G) ⊗[R] SignedSym (oddGrading G) :=
  (evenOddTensorEquiv G).trans
    (Algebra.TensorProduct.congr
      (equivSymmetricAlgebra (evenGrading G) fun _ hp ↦ evenGrading_piece_of_odd G hp)
      AlgEquiv.refl)

/-- Explicit definition of `PaperLib.SignedSym.evenOddSymTensorEquiv`. -/
theorem evenOddSymTensorEquiv_def (G : InternalGrading R V ℤ) :
    evenOddSymTensorEquiv G =
      (evenOddTensorEquiv G).trans
        (Algebra.TensorProduct.congr
          (equivSymmetricAlgebra (evenGrading G) fun _ hp ↦ evenGrading_piece_of_odd G hp)
          AlgEquiv.refl) := (rfl)

/-- On an even element `u : evenSubmodule G`, `evenOddSymTensorEquiv G` sends
`generator G (u : V)` to `SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1`. -/
@[grind =]
theorem evenOddSymTensorEquiv_generator_even (G : InternalGrading R V ℤ) (u : evenSubmodule G) :
    evenOddSymTensorEquiv G (generator G (u : V)) =
      SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1 := by
  simp [evenOddSymTensorEquiv]

/-- On an odd element `w : oddSubmodule G`, `evenOddSymTensorEquiv G` sends `generator G (w : V)`
to `1 ⊗ₜ[R] generator (oddGrading G) w`. -/
@[grind =]
theorem evenOddSymTensorEquiv_generator_odd (G : InternalGrading R V ℤ) (w : oddSubmodule G) :
    evenOddSymTensorEquiv G (generator G (w : V)) =
      1 ⊗ₜ[R] generator (oddGrading G) w := by
  simp [evenOddSymTensorEquiv]

/-- `evenOddSymTensorEquiv G` splits `generator G v` into the sum of its symmetric even-part and
signed-symmetric odd-part pure tensors. -/
@[simp]
theorem evenOddSymTensorEquiv_generator (G : InternalGrading R V ℤ) (v : V) :
    evenOddSymTensorEquiv G (generator G v) =
      SymmetricAlgebra.ι R (evenSubmodule G) (paritySplitLinearEquiv G v).1 ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] generator (oddGrading G) (paritySplitLinearEquiv G v).2 := by
  conv_lhs => rw [← (paritySplitLinearEquiv G).symm_apply_apply v]
  rw [paritySplitLinearEquiv_symm_apply, map_add, map_add,
    evenOddSymTensorEquiv_generator_even, evenOddSymTensorEquiv_generator_odd]

/-- The inverse `(evenOddSymTensorEquiv G).symm` sends `SymmetricAlgebra.ι R _ u ⊗ₜ[R] 1` to
`generator G (u : V)`. -/
@[simp, grind =]
theorem evenOddSymTensorEquiv_symm_ι_tmul_one (G : InternalGrading R V ℤ) (u : evenSubmodule G) :
    (evenOddSymTensorEquiv G).symm (SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1) =
      generator G (u : V) :=
  (evenOddSymTensorEquiv G).injective (by simp)

/-- The inverse `(evenOddSymTensorEquiv G).symm` sends `1 ⊗ₜ[R] generator (oddGrading G) w` to
`generator G (w : V)`. -/
@[simp, grind =]
theorem evenOddSymTensorEquiv_symm_one_tmul_generator (G : InternalGrading R V ℤ)
    (w : oddSubmodule G) :
    (evenOddSymTensorEquiv G).symm (1 ⊗ₜ[R] generator (oddGrading G) w) =
      generator G (w : V) :=
  (evenOddSymTensorEquiv G).injective (by simp)

/-- **Even–Odd Symmetric–Exterior Splitting (`2 ∈ Rˣ`)**: when `2` is invertible in `R`,
`SignedSym G` is canonically isomorphic as an `R`-algebra to
`SymmetricAlgebra R (evenSubmodule G) ⊗[R] ExteriorAlgebra R (oddSubmodule G)`. -/
noncomputable def evenOddSymExteriorEquiv (G : InternalGrading R V ℤ) [Invertible (2 : R)] :
    SignedSym G ≃ₐ[R]
      SymmetricAlgebra R (evenSubmodule G) ⊗[R] ExteriorAlgebra R (oddSubmodule G) :=
  (evenOddTensorEquiv G).trans
    (Algebra.TensorProduct.congr
      (equivSymmetricAlgebra (evenGrading G) fun _ hp ↦ evenGrading_piece_of_odd G hp)
      (equivExteriorAlgebra (oddGrading G) fun _ hp ↦ oddGrading_piece_of_even G hp))

/-- Explicit definition of `PaperLib.SignedSym.evenOddSymExteriorEquiv`. -/
theorem evenOddSymExteriorEquiv_def (G : InternalGrading R V ℤ) [Invertible (2 : R)] :
    evenOddSymExteriorEquiv G =
      (evenOddTensorEquiv G).trans
        (Algebra.TensorProduct.congr
          (equivSymmetricAlgebra (evenGrading G) fun _ hp ↦ evenGrading_piece_of_odd G hp)
          (equivExteriorAlgebra (oddGrading G) fun _ hp ↦ oddGrading_piece_of_even G hp)) := (rfl)

/-- On an even element `u : evenSubmodule G`, `evenOddSymExteriorEquiv G` sends
`generator G (u : V)` to `SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1`. -/
@[grind =]
theorem evenOddSymExteriorEquiv_generator_even (G : InternalGrading R V ℤ) [Invertible (2 : R)]
    (u : evenSubmodule G) :
    evenOddSymExteriorEquiv G (generator G (u : V)) =
      SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1 := by
  simp [evenOddSymExteriorEquiv]

/-- On an odd element `w : oddSubmodule G`, `evenOddSymExteriorEquiv G` sends
`generator G (w : V)` to `1 ⊗ₜ[R] ExteriorAlgebra.ι R w`. -/
@[grind =]
theorem evenOddSymExteriorEquiv_generator_odd (G : InternalGrading R V ℤ) [Invertible (2 : R)]
    (w : oddSubmodule G) :
    evenOddSymExteriorEquiv G (generator G (w : V)) =
      1 ⊗ₜ[R] ExteriorAlgebra.ι R w := by
  simp [evenOddSymExteriorEquiv]

/-- `evenOddSymExteriorEquiv G` splits `generator G v` into the sum of its symmetric even-part and
exterior odd-part pure tensors. -/
@[simp]
theorem evenOddSymExteriorEquiv_generator (G : InternalGrading R V ℤ) [Invertible (2 : R)]
    (v : V) :
    evenOddSymExteriorEquiv G (generator G v) =
      SymmetricAlgebra.ι R (evenSubmodule G) (paritySplitLinearEquiv G v).1 ⊗ₜ[R] 1 +
        1 ⊗ₜ[R] ExteriorAlgebra.ι R (paritySplitLinearEquiv G v).2 := by
  conv_lhs => rw [← (paritySplitLinearEquiv G).symm_apply_apply v]
  rw [paritySplitLinearEquiv_symm_apply, map_add, map_add,
    evenOddSymExteriorEquiv_generator_even, evenOddSymExteriorEquiv_generator_odd]

/-- The inverse `(evenOddSymExteriorEquiv G).symm` sends `SymmetricAlgebra.ι R _ u ⊗ₜ[R] 1` to
`generator G (u : V)`. -/
@[simp, grind =]
theorem evenOddSymExteriorEquiv_symm_ι_tmul_one (G : InternalGrading R V ℤ) [Invertible (2 : R)]
    (u : evenSubmodule G) :
    (evenOddSymExteriorEquiv G).symm (SymmetricAlgebra.ι R (evenSubmodule G) u ⊗ₜ[R] 1) =
      generator G (u : V) :=
  (evenOddSymExteriorEquiv G).injective (by simp)

/-- The inverse `(evenOddSymExteriorEquiv G).symm` sends `1 ⊗ₜ[R] ExteriorAlgebra.ι R w` to
`generator G (w : V)`. -/
@[simp, grind =]
theorem evenOddSymExteriorEquiv_symm_one_tmul_ι (G : InternalGrading R V ℤ) [Invertible (2 : R)]
    (w : oddSubmodule G) :
    (evenOddSymExteriorEquiv G).symm (1 ⊗ₜ[R] ExteriorAlgebra.ι R w) =
      generator G (w : V) :=
  (evenOddSymExteriorEquiv G).injective (by simp)

end EvenOddSplitting

/-! ### 3. Non-vacuity and non-tautology examples on `[Nontrivial R]` modules -/

section Examples

open PaperLib.InternalGrading

example (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ G : InternalGrading R (R × R) ℤ,
      Nontrivial (evenSubmodule G) ∧ Nontrivial (oddSubmodule G) ∧
        evenOddSymExteriorEquiv G (generator G (1, 1)) ≠ 0 := by
  let G := (concentrated R R 2).prod (concentrated R R 1)
  have hev_mem : ((1 : R), (0 : R)) ∈ evenSubmodule G :=
    mem_evenSubmodule_of_mem_piece G (p := 2) ⟨1, rfl⟩ (by simp [G])
  have hodd_mem : ((0 : R), (1 : R)) ∈ oddSubmodule G :=
    mem_oddSubmodule_of_mem_piece G (p := 1) ⟨0, by omega⟩ (by simp [G])
  refine ⟨G, ⟨⟨⟨(1, 0), hev_mem⟩, 0, fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h)⟩⟩,
    ⟨⟨⟨(0, 1), hodd_mem⟩, 0, fun h ↦ one_ne_zero (congrArg (Prod.snd ∘ Subtype.val) h)⟩⟩, ?_⟩
  intro hzero
  have hinj := (evenOddSymExteriorEquiv G).injective (hzero.trans (map_zero _).symm)
  let φ : SignedSym G →ₐ[R] Polynomial R :=
    lift G ((LinearMap.fst R R R).smulRight Polynomial.X) fun p q x y hx _ ↦ by
      rw [InternalGrading.prod_piece, Submodule.mem_prod] at hx
      rcases mem_concentrated_piece_iff.mp hx.1 with rfl | hx1
      · rw [← Int.negOnePow_def, Int.negOnePow_even _ ⟨q, by ring⟩, one_smul, mul_comm]
      · simp [hx1]
  have heval : φ (generator G (1, 1)) = Polynomial.X := by simp [φ]
  rw [hinj, map_zero] at heval
  exact Polynomial.X_ne_zero heval.symm

end Examples

end SignedSym

end PaperLib
