module

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Grading

import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Supercommutativity

/-!
# Koszul Commutator Presentation, Supercommutativity, Quotients, and Direct Sums

For an `R`-module `V` equipped with an internal `ℤ`-grading `G = (V_p)_{p ∈ ℤ}` over an arbitrary
commutative ring `R`, this module establishes (proved unconditionally under standard Lean axioms)
the two-sided Koszul commutator presentation of the signed symmetric algebra `TauCeti.SignedSym G`,
its graded-commutative and parity-coarsened supercommutative algebraic properties, exact quotient
presentations modulo homogeneous submodules, and the universal coproduct property on arbitrary
direct sums:

1. **Generator Koszul ideal, homogeneous Koszul commutator ideal, and submodule relation ideal**:
   `PaperLib.SignedSym.genKoszulIdeal G` (spanned by homogeneous generator Koszul differences),
   `PaperLib.SignedSym.koszulCommutatorIdeal G` (spanned by all homogeneous input-degree Koszul
   differences in `TensorAlgebra R V`), and `PaperLib.SignedSym.submoduleIdeal G U` (spanned by
   `generator G '' U` in `SignedSym G`).
2. **Two-sided Koszul ideal presentation and universal kernel characterization**:
   `genKoszulIdeal G = koszulCommutatorIdeal G = TwoSidedIdeal.ker (quotient G)`, the descended
   isomorphism `PaperLib.SignedSym.quotientKoszulAlgEquiv G`, and the four-way `List.TFAE` kernel
   characterization `PaperLib.SignedSym.koszulCommutatorIdeal_le_ker_tfae` into any associative
   unital `R`-algebra `B`.
3. **Graded commutativity, parity supercommutativity, central even subalgebra, odd `2`-torsion, and
   sharp commutativity criterion**: `PaperLib.SignedSym.instIsGradedCommutativeSignedSymPiece`,
   `Superalgebra.IsSuperCommutative (parityGrading (signedSymPiece G))`, inclusion of
   `parityGrading (signedSymPiece G) 0` and even homogeneous pieces in
   `Subalgebra.center R (SignedSym G)`, `2 • a ^ 2 = 0` on odd homogeneous elements, and
   `PaperLib.SignedSym.forall_mul_comm_iff_generator_odd`.
4. **Exact quotient presentation modulo homogeneous submodules**: surjectivity of
   `map G (G.quotient U hU) U.mkQ _`, identification of its two-sided kernel with
   `submoduleIdeal G U`, and `PaperLib.SignedSym.quotientSubmoduleAlgEquiv G U hU`.
5. **Universal coproduct property on arbitrary direct sums**: degree-`0` summand inclusions
   `PaperLib.SignedSym.lofAlgHom` / `PaperLib.SignedSym.gradedLof` and the equivalence
   `PaperLib.SignedSym.directSumAlgHomEquiv`.
6. **Non-vacuity and non-tautology witnesses**: rank-`2` odd-degree (`Fin 2 →₀ ℤ` in degree `1`)
   noncommutativity and nontrivial proper Koszul commutator ideal witness, paired with the rank-`2`
   even-degree (`Fin 2 →₀ R` in degree `2`) nontrivial commutativity witness.

## Main definitions

* `PaperLib.SignedSym.genKoszulIdeal`, `PaperLib.SignedSym.koszulCommutatorIdeal`,
  `PaperLib.SignedSym.submoduleIdeal`: two-sided generator and homogeneous Koszul commutator ideals
  in `TensorAlgebra R V` and the submodule relation ideal in `SignedSym G`.
* `PaperLib.SignedSym.quotientKoszulAlgEquiv`: canonical isomorphism
  `(TensorAlgebra R V ⧸ (koszulCommutatorIdeal G).asIdeal) ≃ₐ[R] SignedSym G`.
* `PaperLib.SignedSym.instIsGradedCommutativeSignedSymPiece`: `IsGradedCommutative` instance on
  `signedSymPiece G`.
* `PaperLib.SignedSym.quotientSubmoduleAlgEquiv`: canonical quotient isomorphism
  `(SignedSym G ⧸ (submoduleIdeal G U).asIdeal) ≃ₐ[R] SignedSym (G.quotient U hU)`.
* `PaperLib.SignedSym.gradedLof`, `PaperLib.SignedSym.lofAlgHom`,
  `PaperLib.SignedSym.directSumAlgHomEquiv`: summand inclusions and universal coproduct equivalence
  on direct sums.

## Main results

* `PaperLib.SignedSym.genKoszulIdeal_eq_koszulCommutatorIdeal`,
  `PaperLib.SignedSym.koszulCommutatorIdeal_eq_ker_quotient`,
  `PaperLib.SignedSym.genKoszulIdeal_eq_ker_quotient`,
  `PaperLib.SignedSym.koszulCommutatorIdeal_le_ker_iff_ι`,
  `PaperLib.SignedSym.koszulCommutatorIdeal_le_ker_iff_piece`,
  `PaperLib.SignedSym.koszulCommutatorIdeal_le_ker_tfae`.
* `PaperLib.SignedSym.isSuperCommutative_parityGrading_signedSymPiece`,
  `PaperLib.SignedSym.parityGrading_zero_le_center`,
  `PaperLib.SignedSym.mem_center_of_mem_parityGrading_zero_presentation`,
  `PaperLib.SignedSym.mem_center_of_mem_signedSymPiece_even`,
  `PaperLib.SignedSym.two_nsmul_sq_eq_zero_of_mem_signedSymPiece_odd`,
  `PaperLib.SignedSym.forall_mul_comm_iff_generator_odd`.
* `PaperLib.SignedSym.map_mkQ_surjective`, `PaperLib.SignedSym.ker_map_mkQ`.
* `PaperLib.SignedSym.exists_odd_finsupp_mul_ne_and_koszulCommutatorIdeal_nontrivial`,
  `PaperLib.SignedSym.even_finsupp_nontrivial_and_forall_mul_comm`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Springer, New York,
  doi:10.1007/978-1-4612-5350-1.

## Tags

signed symmetric algebra, Koszul sign rule, graded commutativity, supercommutative algebra,
direct sum coproduct
-/

public section

namespace PaperLib.SignedSym

open TauCeti
open TauCeti.SignedSym
open DirectSum
open scoped DirectSum

/-! ### 1. Generator Koszul ideal, homogeneous Koszul commutator ideal, and submodule ideal -/

section Ideals

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The **generator Koszul ideal** `I_gen(G)` of `TensorAlgebra R V`: the two-sided ideal generated
by homogeneous generator Koszul differences
`TensorAlgebra.ι R x * TensorAlgebra.ι R y - ((p * q).negOnePow : ℤ) • (ι R y * ι R x)` for
`x ∈ G.piece p` and `y ∈ G.piece q`. -/
def genKoszulIdeal (G : InternalGrading R V ℤ) : TwoSidedIdeal (TensorAlgebra R V) :=
  TwoSidedIdeal.span
    {z | ∃ (p q : ℤ) (x y : V), x ∈ G.piece p ∧ y ∈ G.piece q ∧
      z = TensorAlgebra.ι R x * TensorAlgebra.ι R y -
        ((p * q).negOnePow : ℤ) • (TensorAlgebra.ι R y * TensorAlgebra.ι R x)}

/-- Defining equation for `PaperLib.SignedSym.genKoszulIdeal`. -/
theorem genKoszulIdeal_def (G : InternalGrading R V ℤ) :
    genKoszulIdeal G =
      TwoSidedIdeal.span
        {z | ∃ (p q : ℤ) (x y : V), x ∈ G.piece p ∧ y ∈ G.piece q ∧
          z = TensorAlgebra.ι R x * TensorAlgebra.ι R y -
            ((p * q).negOnePow : ℤ) • (TensorAlgebra.ι R y * TensorAlgebra.ι R x)} :=
  (rfl)

/-- Every homogeneous generator Koszul difference belongs to `genKoszulIdeal G`. -/
theorem ι_mul_ι_sub_mem_genKoszulIdeal (G : InternalGrading R V ℤ) {p q : ℤ} {x y : V}
    (hx : x ∈ G.piece p) (hy : y ∈ G.piece q) :
    TensorAlgebra.ι R x * TensorAlgebra.ι R y -
      ((p * q).negOnePow : ℤ) • (TensorAlgebra.ι R y * TensorAlgebra.ι R x) ∈
        genKoszulIdeal G :=
  TwoSidedIdeal.subset_span ⟨p, q, x, y, hx, hy, rfl⟩

/-- The **homogeneous Koszul commutator ideal** `I_Kos(G)` of `TensorAlgebra R V`: the two-sided
ideal generated by all homogeneous input-degree Koszul differences
`a * b - ((p * q).negOnePow : ℤ) • (b * a)` for `a ∈ tensorAlgebraPiece G p` and
`b ∈ tensorAlgebraPiece G q`. -/
def koszulCommutatorIdeal (G : InternalGrading R V ℤ) : TwoSidedIdeal (TensorAlgebra R V) :=
  TwoSidedIdeal.span
    {z | ∃ (p q : ℤ) (a b : TensorAlgebra R V),
      a ∈ tensorAlgebraPiece G p ∧ b ∈ tensorAlgebraPiece G q ∧
        z = a * b - ((p * q).negOnePow : ℤ) • (b * a)}

/-- Defining equation for `PaperLib.SignedSym.koszulCommutatorIdeal`. -/
theorem koszulCommutatorIdeal_def (G : InternalGrading R V ℤ) :
    koszulCommutatorIdeal G =
      TwoSidedIdeal.span
        {z | ∃ (p q : ℤ) (a b : TensorAlgebra R V),
          a ∈ tensorAlgebraPiece G p ∧ b ∈ tensorAlgebraPiece G q ∧
            z = a * b - ((p * q).negOnePow : ℤ) • (b * a)} :=
  (rfl)

/-- Every homogeneous input-degree Koszul difference belongs to `koszulCommutatorIdeal G`. -/
theorem mul_sub_mem_koszulCommutatorIdeal (G : InternalGrading R V ℤ) {p q : ℤ}
    {a b : TensorAlgebra R V} (ha : a ∈ tensorAlgebraPiece G p)
    (hb : b ∈ tensorAlgebraPiece G q) :
    a * b - ((p * q).negOnePow : ℤ) • (b * a) ∈ koszulCommutatorIdeal G :=
  TwoSidedIdeal.subset_span ⟨p, q, a, b, ha, hb, rfl⟩

/-- The **submodule relation ideal** `J_G(U)` of `SignedSym G` attached to an `R`-submodule
`U ≤ V`: the two-sided ideal generated by `generator G '' U`. -/
def submoduleIdeal (G : InternalGrading R V ℤ) (U : Submodule R V) :
    TwoSidedIdeal (SignedSym G) :=
  TwoSidedIdeal.span (generator G '' (U : Set V))

/-- Defining equation for `PaperLib.SignedSym.submoduleIdeal`. -/
theorem submoduleIdeal_def (G : InternalGrading R V ℤ) (U : Submodule R V) :
    submoduleIdeal G U = TwoSidedIdeal.span (generator G '' (U : Set V)) :=
  (rfl)

/-- Every generator `generator G u` with `u ∈ U` belongs to `submoduleIdeal G U`. -/
@[simp]
theorem generator_mem_submoduleIdeal (G : InternalGrading R V ℤ) {U : Submodule R V}
    {u : V} (hu : u ∈ U) :
    generator G u ∈ submoduleIdeal G U :=
  TwoSidedIdeal.subset_span ⟨u, hu, rfl⟩

/-- `submoduleIdeal G` is monotone with respect to submodule inclusion `U₁ ≤ U₂`. -/
theorem submoduleIdeal_mono (G : InternalGrading R V ℤ) {U₁ U₂ : Submodule R V}
    (h : U₁ ≤ U₂) : submoduleIdeal G U₁ ≤ submoduleIdeal G U₂ :=
  TwoSidedIdeal.span_mono (Set.image_mono h)

/-- The submodule relation ideal attached to the zero submodule `⊥` is `⊥`. -/
@[simp]
theorem submoduleIdeal_bot (G : InternalGrading R V ℤ) : submoduleIdeal G ⊥ = ⊥ := by
  rw [submoduleIdeal_def, eq_bot_iff, TwoSidedIdeal.span_le]
  rintro _ ⟨u, hu, rfl⟩
  rw [(Submodule.mem_bot R).mp hu, map_zero]
  exact zero_mem _

end Ideals
/-! ### 2. Two-sided Koszul presentation and universal kernel characterization -/

section KoszulPresentation

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem genKoszulIdeal_le_koszulCommutatorIdeal (G : InternalGrading R V ℤ) :
    genKoszulIdeal G ≤ koszulCommutatorIdeal G :=
  TwoSidedIdeal.span_mono fun _ ⟨p, q, x, y, hx, hy, hz⟩ ↦
    ⟨p, q, TensorAlgebra.ι R x, TensorAlgebra.ι R y,
      ι_mem_tensorAlgebraPiece G hx, ι_mem_tensorAlgebraPiece G hy, hz⟩

private theorem koszulCommutatorIdeal_le_ker_quotient (G : InternalGrading R V ℤ) :
    koszulCommutatorIdeal G ≤ TwoSidedIdeal.ker (quotient G) :=
  TwoSidedIdeal.span_le.2 fun _ ⟨p, q, a, b, ha, hb, hz⟩ ↦ by
    rw [hz, SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_zsmul, map_mul,
      mul_eq_uzpow_smul_mul G (quotient_mem_signedSymPiece G ha)
        (quotient_mem_signedSymPiece G hb),
      ← Int.negOnePow_def, Units.smul_def, sub_self]

private theorem ker_quotient_le_genKoszulIdeal (G : InternalGrading R V ℤ) :
    TwoSidedIdeal.ker (quotient G) ≤ genKoszulIdeal G := by
  intro z hz
  rw [TwoSidedIdeal.mem_ker] at hz
  have hz' : z ∈ RingHom.ker (quotient G).toRingHom := hz
  have hker : RingHom.ker (quotient G).toRingHom =
      (TwoSidedIdeal.span {w | ∃ a b, signedSwapRel G a b ∧ w = a - b}).asIdeal := by
    simpa only [AlgHom.toRingHom_eq_coe, RingQuot.mkAlgHom_coe] using
      RingQuot.ker_mkRingHom_eq_span (signedSwapRel G)
  rw [hker, TwoSidedIdeal.mem_asIdeal] at hz'
  refine TwoSidedIdeal.span_mono ?_ hz'
  rintro _ ⟨_, _, ⟨p, q, x, y, hx, hy⟩, rfl⟩
  exact ⟨p, q, x, y, hx, hy, by rw [← Int.negOnePow_def, Units.smul_def]⟩

/-- In `TensorAlgebra R V`, `genKoszulIdeal G` coincides with `koszulCommutatorIdeal G`. -/
theorem genKoszulIdeal_eq_koszulCommutatorIdeal (G : InternalGrading R V ℤ) :
    genKoszulIdeal G = koszulCommutatorIdeal G :=
  le_antisymm (genKoszulIdeal_le_koszulCommutatorIdeal G)
    ((koszulCommutatorIdeal_le_ker_quotient G).trans (ker_quotient_le_genKoszulIdeal G))

/-- `koszulCommutatorIdeal G` equals `TwoSidedIdeal.ker (quotient G)`. -/
theorem koszulCommutatorIdeal_eq_ker_quotient (G : InternalGrading R V ℤ) :
    koszulCommutatorIdeal G = TwoSidedIdeal.ker (quotient G) :=
  le_antisymm (koszulCommutatorIdeal_le_ker_quotient G)
    ((ker_quotient_le_genKoszulIdeal G).trans (genKoszulIdeal_le_koszulCommutatorIdeal G))

/-- `genKoszulIdeal G` equals `TwoSidedIdeal.ker (quotient G)`. -/
theorem genKoszulIdeal_eq_ker_quotient (G : InternalGrading R V ℤ) :
    genKoszulIdeal G = TwoSidedIdeal.ker (quotient G) := by
  rw [genKoszulIdeal_eq_koszulCommutatorIdeal, koszulCommutatorIdeal_eq_ker_quotient]

/-- Viewing `koszulCommutatorIdeal G` as a left `Ideal` recovers `RingHom.ker (quotient G)`. -/
theorem asIdeal_koszulCommutatorIdeal_eq_ker_quotient (G : InternalGrading R V ℤ) :
    (koszulCommutatorIdeal G).asIdeal = RingHom.ker (quotient G) := by
  ext x
  rw [TwoSidedIdeal.mem_asIdeal, koszulCommutatorIdeal_eq_ker_quotient,
    TwoSidedIdeal.mem_ker, RingHom.mem_ker]

/-- Viewing `genKoszulIdeal G` as a left `Ideal` recovers `RingHom.ker (quotient G)`. -/
theorem asIdeal_genKoszulIdeal_eq_ker_quotient (G : InternalGrading R V ℤ) :
    (genKoszulIdeal G).asIdeal = RingHom.ker (quotient G) := by
  rw [genKoszulIdeal_eq_koszulCommutatorIdeal, asIdeal_koszulCommutatorIdeal_eq_ker_quotient]

/-- Over a nontrivial commutative ring `R`, `1` does not belong to `koszulCommutatorIdeal G`. -/
theorem one_notMem_koszulCommutatorIdeal [Nontrivial R] (G : InternalGrading R V ℤ) :
    (1 : TensorAlgebra R V) ∉ koszulCommutatorIdeal G := by
  rw [koszulCommutatorIdeal_eq_ker_quotient, TwoSidedIdeal.mem_ker, map_one]
  exact one_ne_zero

/-- Over a nontrivial commutative ring `R`, `koszulCommutatorIdeal G` is proper (`≠ ⊤`). -/
theorem koszulCommutatorIdeal_ne_top [Nontrivial R] (G : InternalGrading R V ℤ) :
    koszulCommutatorIdeal G ≠ ⊤ := fun h ↦
  one_notMem_koszulCommutatorIdeal G (h.symm ▸ TwoSidedIdeal.mem_top _)

/-- The canonical `R`-algebra isomorphism
`(TensorAlgebra R V ⧸ (koszulCommutatorIdeal G).asIdeal) ≃ₐ[R] SignedSym G` descended from
`quotient G`, sending the coset of `TensorAlgebra.ι R v` to `generator G v`. -/
noncomputable def quotientKoszulAlgEquiv (G : InternalGrading R V ℤ) :
    (TensorAlgebra R V ⧸ (koszulCommutatorIdeal G).asIdeal) ≃ₐ[R] SignedSym G :=
  let I := (koszulCommutatorIdeal G).asIdeal
  let π : TensorAlgebra R V →ₐ[R] TensorAlgebra R V ⧸ I := Ideal.Quotient.mkₐ R I
  have hI : ∀ a ∈ I, quotient G a = 0 := fun _ ha ↦
    RingHom.mem_ker.mp ((asIdeal_koszulCommutatorIdeal_eq_ker_quotient G).le ha)
  let g : V →ₗ[R] TensorAlgebra R V ⧸ I := π.toLinearMap.comp (TensorAlgebra.ι R)
  have hg : ∀ (p q : ℤ) (x y : V), x ∈ G.piece p → y ∈ G.piece q →
      g x * g y = ((-1 : ℤˣ) ^ (p * q)) • (g y * g x) := fun p q x y hx hy ↦ by
    have hgx : g x = π (TensorAlgebra.ι R x) := rfl
    have hgy : g y = π (TensorAlgebra.ι R y) := rfl
    rw [← Int.negOnePow_def, Units.smul_def, hgx, hgy, ← map_mul π, ← map_mul π,
      ← map_zsmul π, ← sub_eq_zero, ← map_sub π]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
      (TwoSidedIdeal.mem_asIdeal.mpr
        (mul_sub_mem_koszulCommutatorIdeal G (ι_mem_tensorAlgebraPiece G hx)
          (ι_mem_tensorAlgebraPiece G hy)))
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ I (quotient G) hI)
    (lift G g hg)
    (hom_ext G fun v ↦ by
      change Ideal.Quotient.lift I (quotient G).toRingHom hI (lift G g hg (generator G v)) =
        generator G v
      rw [lift_generator]
      exact quotient_ι G v)
    (by
      have hcomp : (lift G g hg).comp (quotient G) = π :=
        TensorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
          change lift G g hg (quotient G (TensorAlgebra.ι R v)) = π (TensorAlgebra.ι R v)
          rw [quotient_ι, lift_generator]
          rfl
      refine AlgHom.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun hcomp x)

/-- Explicit definition of `(quotientKoszulAlgEquiv G).toAlgHom` via `Ideal.Quotient.liftₐ`. -/
theorem quotientKoszulAlgEquiv_def (G : InternalGrading R V ℤ) :
    (quotientKoszulAlgEquiv G).toAlgHom =
      Ideal.Quotient.liftₐ (koszulCommutatorIdeal G).asIdeal (quotient G) fun _ ha ↦
        RingHom.mem_ker.mp ((asIdeal_koszulCommutatorIdeal_eq_ker_quotient G).le ha) :=
  (rfl)

/-- Evaluating `quotientKoszulAlgEquiv G` on the coset of `x` recovers `quotient G x`. -/
@[simp, grind =]
theorem quotientKoszulAlgEquiv_mk (G : InternalGrading R V ℤ) (x : TensorAlgebra R V) :
    quotientKoszulAlgEquiv G (Ideal.Quotient.mk (koszulCommutatorIdeal G).asIdeal x) =
      quotient G x :=
  (rfl)

/-- The inverse `(quotientKoszulAlgEquiv G).symm` sends `generator G v` to the coset of
`TensorAlgebra.ι R v`. -/
@[simp, grind =]
theorem quotientKoszulAlgEquiv_symm_generator (G : InternalGrading R V ℤ) (v : V) :
    (quotientKoszulAlgEquiv G).symm (generator G v) =
      Ideal.Quotient.mk (koszulCommutatorIdeal G).asIdeal (TensorAlgebra.ι R v) := by
  apply (quotientKoszulAlgEquiv G).injective
  simp

section UniversalKernel

variable {B : Type*} [Ring B] [Algebra R B]

/-- For any associative unital `R`-algebra `B`, `F : TensorAlgebra R V →ₐ[R] B` annihilates
`koszulCommutatorIdeal G` if and only if homogeneous generator images supercommute in `B`. -/
theorem koszulCommutatorIdeal_le_ker_iff_ι (G : InternalGrading R V ℤ)
    (F : TensorAlgebra R V →ₐ[R] B) :
    koszulCommutatorIdeal G ≤ TwoSidedIdeal.ker F ↔
      ∀ (p q : ℤ), ∀ x ∈ G.piece p, ∀ y ∈ G.piece q,
        F (TensorAlgebra.ι R x) * F (TensorAlgebra.ι R y) =
          ((p * q).negOnePow : ℤ) • (F (TensorAlgebra.ι R y) * F (TensorAlgebra.ι R x)) := by
  rw [← genKoszulIdeal_eq_koszulCommutatorIdeal, genKoszulIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h p q x hx y hy ↦ ?_, fun h _ ⟨p, q, x, y, hx, hy, hz⟩ ↦ ?_⟩
  · have hmem : TensorAlgebra.ι R x * TensorAlgebra.ι R y -
        ((p * q).negOnePow : ℤ) • (TensorAlgebra.ι R y * TensorAlgebra.ι R x) ∈
        TwoSidedIdeal.ker F := h ⟨p, q, x, y, hx, hy, rfl⟩
    rwa [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_zsmul, map_mul, sub_eq_zero] at hmem
  · rw [hz, SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_zsmul, map_mul,
      h p q x hx y hy, sub_self]

/-- For any associative unital `R`-algebra `B`, `F : TensorAlgebra R V →ₐ[R] B` annihilates
`koszulCommutatorIdeal G` if and only if all homogeneous tensor-algebra elements supercommute under
`F`. -/
theorem koszulCommutatorIdeal_le_ker_iff_piece (G : InternalGrading R V ℤ)
    (F : TensorAlgebra R V →ₐ[R] B) :
    koszulCommutatorIdeal G ≤ TwoSidedIdeal.ker F ↔
      ∀ (p q : ℤ), ∀ a ∈ tensorAlgebraPiece G p, ∀ b ∈ tensorAlgebraPiece G q,
        F a * F b = ((p * q).negOnePow : ℤ) • (F b * F a) := by
  rw [koszulCommutatorIdeal_def, TwoSidedIdeal.span_le]
  refine ⟨fun h p q a ha b hb ↦ ?_, fun h _ ⟨p, q, a, b, ha, hb, hz⟩ ↦ ?_⟩
  · have hmem : a * b - ((p * q).negOnePow : ℤ) • (b * a) ∈ TwoSidedIdeal.ker F :=
      h ⟨p, q, a, b, ha, hb, rfl⟩
    rwa [TwoSidedIdeal.mem_ker, map_sub, map_mul, map_zsmul, map_mul, sub_eq_zero] at hmem
  · rw [hz, SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_zsmul, map_mul,
      h p q a ha b hb, sub_self]

/-- Four-way equivalence characterizing when `F : TensorAlgebra R V →ₐ[R] B` into an associative
unital `R`-algebra `B` kills the Koszul commutator ideal. -/
theorem koszulCommutatorIdeal_le_ker_tfae (G : InternalGrading R V ℤ)
    (F : TensorAlgebra R V →ₐ[R] B) :
    List.TFAE
      [koszulCommutatorIdeal G ≤ TwoSidedIdeal.ker F,
       genKoszulIdeal G ≤ TwoSidedIdeal.ker F,
       ∀ (p q : ℤ), ∀ x ∈ G.piece p, ∀ y ∈ G.piece q,
         F (TensorAlgebra.ι R x) * F (TensorAlgebra.ι R y) =
           ((p * q).negOnePow : ℤ) • (F (TensorAlgebra.ι R y) * F (TensorAlgebra.ι R x)),
       ∀ (p q : ℤ), ∀ a ∈ tensorAlgebraPiece G p, ∀ b ∈ tensorAlgebraPiece G q,
         F a * F b = ((p * q).negOnePow : ℤ) • (F b * F a)] := by
  tfae_have 1 ↔ 2 := by rw [genKoszulIdeal_eq_koszulCommutatorIdeal]
  tfae_have 1 ↔ 3 := koszulCommutatorIdeal_le_ker_iff_ι G F
  tfae_have 1 ↔ 4 := koszulCommutatorIdeal_le_ker_iff_piece G F
  tfae_finish

end UniversalKernel

end KoszulPresentation

/-! ### 3. Graded commutativity, parity supercommutativity, center, and commutativity criterion -/

section GradedCommutative

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Equipped with `signedSymPiece G`, `SignedSym G` is Koszul graded-commutative over every
commutative ring `R`. -/
instance instIsGradedCommutativeSignedSymPiece (G : InternalGrading R V ℤ) :
    IsGradedCommutative (signedSymPiece G) where
  mul_comm_koszul _ _ _ _ ha hb := by
    rw [Int.negOnePow_def]
    exact SignedSym.mul_eq_uzpow_smul_mul G ha hb

end GradedCommutative

section SupercommutativityAndCenter

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Coarsening `signedSymPiece G` modulo `2` to `parityGrading (signedSymPiece G)` endows
`SignedSym G` with a supercommutative `ZMod 2`-graded `R`-superalgebra structure. -/
theorem isSuperCommutative_parityGrading_signedSymPiece (G : InternalGrading R V ℤ) :
    Superalgebra.IsSuperCommutative (parityGrading (signedSymPiece G)) :=
  inferInstance

/-- Every homogeneous element `a ∈ signedSymPiece G p` of even input degree `p` lies in
`Subalgebra.center R (SignedSym G)`. -/
theorem mem_center_of_mem_signedSymPiece_even (G : InternalGrading R V ℤ) {p : ℤ} (hp : Even p)
    {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    a ∈ Subalgebra.center R (SignedSym G) :=
  IsGradedCommutative.mem_center_of_even hp ha

/-- The even parity submodule `parityGrading (signedSymPiece G) 0` is contained in the algebra
center `Subalgebra.center R (SignedSym G)`. -/
theorem parityGrading_zero_le_center (G : InternalGrading R V ℤ) :
    (parityGrading (signedSymPiece G) 0 : Set (SignedSym G)) ⊆
      Subalgebra.center R (SignedSym G) := by
  change parityGrading (signedSymPiece G) 0 ≤
    (Subalgebra.center R (SignedSym G)).toSubmodule
  rw [parityGrading_zero]
  exact iSup_le fun k _ ha ↦ mem_center_of_mem_signedSymPiece_even G ⟨k, by ring⟩ ha

/-- Every element of `parityGrading (signedSymPiece G) 0` lies in
`Subalgebra.center R (SignedSym G)`. -/
theorem mem_center_of_mem_parityGrading_zero_presentation (G : InternalGrading R V ℤ)
    {a : SignedSym G} (ha : a ∈ parityGrading (signedSymPiece G) 0) :
    a ∈ Subalgebra.center R (SignedSym G) :=
  parityGrading_zero_le_center G ha

/-- Every odd-degree homogeneous element `a ∈ signedSymPiece G p` (`Odd p`) satisfies
`2 • a ^ 2 = 0` over any commutative ring `R`. -/
theorem two_nsmul_sq_eq_zero_of_mem_signedSymPiece_odd (G : InternalGrading R V ℤ) {p : ℤ}
    (hp : Odd p) {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    2 • a ^ 2 = 0 :=
  two_nsmul_sq_eq_zero_of_odd hp ha

/-- Whenever `2` is a unit in `R`, every odd-degree homogeneous element `a ∈ signedSymPiece G p`
(`Odd p`) satisfies `a ^ 2 = 0`. -/
theorem sq_eq_zero_of_mem_signedSymPiece_odd_of_isUnit_two (G : InternalGrading R V ℤ)
    (h2 : IsUnit (2 : R)) {p : ℤ} (hp : Odd p) {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    a ^ 2 = 0 :=
  sq_eq_zero_of_odd_of_isUnit_two h2 hp ha

/-- **Commutativity Criterion for Signed Symmetric Algebras**: `SignedSym G` is a commutative ring
if and only if homogeneous generators of odd degrees commute with one another. -/
theorem forall_mul_comm_iff_generator_odd (G : InternalGrading R V ℤ) :
    (∀ a b : SignedSym G, a * b = b * a) ↔
      ∀ (p q : ℤ), Odd p → Odd q → ∀ x ∈ G.piece p, ∀ y ∈ G.piece q,
        generator G x * generator G y = generator G y * generator G x := by
  refine ⟨fun h _ _ _ _ x _ y _ ↦ h _ _, fun hodd a b ↦ ?_⟩
  have hhom_gen : ∀ (p q : ℤ), ∀ x ∈ G.piece p, ∀ y ∈ G.piece q,
      generator G x * generator G y = generator G y * generator G x := by
    intro p q x hx y hy
    rcases Int.even_or_odd p with hp | hp
    · exact IsGradedCommutative.mul_comm_of_even_left hp
        (generator_mem_signedSymPiece G hx) (generator_mem_signedSymPiece G hy)
    · rcases Int.even_or_odd q with hq | hq
      · exact IsGradedCommutative.mul_comm_of_even_right hq
          (generator_mem_signedSymPiece G hx) (generator_mem_signedSymPiece G hy)
      · exact hodd p q hp hq x hx y hy
  have hgen_gen : ∀ x y : V,
      generator G x * generator G y = generator G y * generator G x := by
    intro x y
    induction x using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | add u v hu hv => rw [map_add, add_mul, mul_add, hu, hv]
    | @homogeneous p x =>
      induction y using DirectSum.Decomposition.inductionOn G.piece with
      | zero => simp
      | add u v hu hv => rw [map_add, mul_add, add_mul, hu, hv]
      | @homogeneous q y => exact hhom_gen p q x.1 x.2 y.1 y.2
  have hgen_left : ∀ (x : V) (z : SignedSym G),
      generator G x * z = z * generator G x := by
    intro x z
    refine induction G
      (fun r ↦ (Algebra.commutes r (generator G x)).symm)
      (fun y ↦ hgen_gen x y)
      (fun u v hu hv ↦ by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
      (fun u v hu hv ↦ by rw [mul_add, add_mul, hu, hv]) z
  refine induction G
    (fun r ↦ Algebra.commutes r b)
    (fun x ↦ hgen_left x b)
    (fun u v hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc])
    (fun u v hu hv ↦ by rw [add_mul, mul_add, hu, hv]) a

end SupercommutativityAndCenter
/-! ### 4. Homogeneous submodule quotient isomorphism -/

section QuotientSubmodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a `G`-homogeneous submodule `U ≤ V`, the induced `R`-algebra morphism
`map G (G.quotient U hU) U.mkQ _` onto `SignedSym (G.quotient U hU)` is surjective. -/
theorem map_mkQ_surjective (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    Function.Surjective (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)) := by
  let π := map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)
  intro b
  change b ∈ π.range
  refine induction (G.quotient U hU)
    (fun r ↦ ⟨algebraMap R (SignedSym G) r, AlgHom.commutes π r⟩)
    (fun q ↦ ?_)
    (fun x y hx hy ↦ Subalgebra.mul_mem _ hx hy)
    (fun x y hx hy ↦ Subalgebra.add_mem _ hx hy) b
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
  exact ⟨generator G v, map_generator G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU) v⟩

private noncomputable def quotientSubmoduleInv (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    SignedSym (G.quotient U hU) →ₐ[R] SignedSym G ⧸ (submoduleIdeal G U).asIdeal :=
  let J := (submoduleIdeal G U).asIdeal
  let ρ : SignedSym G →ₐ[R] SignedSym G ⧸ J := Ideal.Quotient.mkₐ R J
  let g : V ⧸ U →ₗ[R] SignedSym G ⧸ J :=
    U.liftQ (ρ.toLinearMap.comp (generator G)) fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
      exact generator_mem_submoduleIdeal G hu
  have hg : ∀ (p q : ℤ) (x y : V ⧸ U),
      x ∈ (G.quotient U hU).piece p → y ∈ (G.quotient U hU).piece q →
        g x * g y = ((-1 : ℤˣ) ^ (p * q)) • (g y * g x) := fun p q x y hx hy ↦ by
    obtain ⟨vx, hvx, rfl⟩ := (G.mem_quotient_piece_iff U hU).mp hx
    obtain ⟨vy, hvy, rfl⟩ := (G.mem_quotient_piece_iff U hU).mp hy
    have hgvx : g (Submodule.Quotient.mk vx) = ρ (generator G vx) := rfl
    have hgvy : g (Submodule.Quotient.mk vy) = ρ (generator G vy) := rfl
    rw [Units.smul_def, hgvx, hgvy, ← map_mul ρ, ← map_mul ρ, ← map_zsmul ρ,
      generator_mul_generator G hvx hvy, Units.smul_def]
  lift (G.quotient U hU) g hg

private theorem quotientSubmoduleInv_generator_mk (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) (v : V) :
    quotientSubmoduleInv G U hU (generator (G.quotient U hU) (Submodule.Quotient.mk v)) =
      Ideal.Quotient.mk (submoduleIdeal G U).asIdeal (generator G v) :=
  lift_generator (G.quotient U hU) _ _ (Submodule.Quotient.mk v)

private theorem quotientSubmoduleInv_comp_map_mkQ (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    (quotientSubmoduleInv G U hU).comp
        (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)) =
      Ideal.Quotient.mkₐ R (submoduleIdeal G U).asIdeal :=
  hom_ext G fun v ↦ by
    change quotientSubmoduleInv G U hU (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)
      (generator G v)) = Ideal.Quotient.mk (submoduleIdeal G U).asIdeal (generator G v)
    rw [map_generator, Submodule.mkQ_apply, quotientSubmoduleInv_generator_mk]

/-- For a `G`-homogeneous submodule `U ≤ V`, the two-sided kernel of the quotient functorial map
`map G (G.quotient U hU) U.mkQ _` equals `submoduleIdeal G U`. -/
theorem ker_map_mkQ (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    TwoSidedIdeal.ker (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)) =
      submoduleIdeal G U := by
  refine le_antisymm ?_ ?_
  · intro a ha
    rw [TwoSidedIdeal.mem_ker] at ha
    have hρa : Ideal.Quotient.mkₐ R (submoduleIdeal G U).asIdeal a = 0 := by
      rw [← quotientSubmoduleInv_comp_map_mkQ G U hU, AlgHom.comp_apply, ha, map_zero]
    exact TwoSidedIdeal.mem_asIdeal.mp
      ((Ideal.Quotient.eq_zero_iff_mem (I := (submoduleIdeal G U).asIdeal)).mp hρa)
  · rw [submoduleIdeal_def, TwoSidedIdeal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_generator, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero U).mpr hu, map_zero]

/-- Viewing `submoduleIdeal G U` as a left `Ideal` recovers `RingHom.ker` of
`map G (G.quotient U hU) U.mkQ _`. -/
theorem asIdeal_submoduleIdeal_eq_ker_map_mkQ (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    (submoduleIdeal G U).asIdeal =
      RingHom.ker (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)) := by
  ext a
  rw [TwoSidedIdeal.mem_asIdeal, ← ker_map_mkQ G U hU, TwoSidedIdeal.mem_ker, RingHom.mem_ker]

/-- Canonical `R`-algebra quotient isomorphism
`(SignedSym G ⧸ (submoduleIdeal G U).asIdeal) ≃ₐ[R] SignedSym (G.quotient U hU)` modulo a
`G`-homogeneous submodule `U ≤ V`. -/
noncomputable def quotientSubmoduleAlgEquiv (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    (SignedSym G ⧸ (submoduleIdeal G U).asIdeal) ≃ₐ[R] SignedSym (G.quotient U hU) :=
  let J := (submoduleIdeal G U).asIdeal
  let π := map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU)
  have hJ : ∀ a ∈ J, π a = 0 := fun _ ha ↦
    (TwoSidedIdeal.mem_ker π).mp ((ker_map_mkQ G U hU).ge (TwoSidedIdeal.mem_asIdeal.mp ha))
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ J π hJ)
    (quotientSubmoduleInv G U hU)
    (hom_ext (G.quotient U hU) fun q ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
      change Ideal.Quotient.lift J π.toRingHom hJ
        (quotientSubmoduleInv G U hU (generator (G.quotient U hU) (Submodule.Quotient.mk v))) =
        generator (G.quotient U hU) (Submodule.Quotient.mk v)
      rw [quotientSubmoduleInv_generator_mk]
      exact map_generator G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU) v)
    (AlgHom.ext fun z ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun (quotientSubmoduleInv_comp_map_mkQ G U hU) x)

/-- Explicit definition of `(quotientSubmoduleAlgEquiv G U hU).toAlgHom` via
`Ideal.Quotient.liftₐ`. -/
theorem quotientSubmoduleAlgEquiv_def (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) :
    (quotientSubmoduleAlgEquiv G U hU).toAlgHom =
      Ideal.Quotient.liftₐ (submoduleIdeal G U).asIdeal
        (map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU))
        (fun _ ha ↦ (TwoSidedIdeal.mem_ker _).mp
          ((ker_map_mkQ G U hU).ge (TwoSidedIdeal.mem_asIdeal.mp ha))) :=
  (rfl)

/-- Evaluating `quotientSubmoduleAlgEquiv G U hU` on the coset of `a` recovers
`map G (G.quotient U hU) U.mkQ _ a`. -/
@[simp, grind =]
theorem quotientSubmoduleAlgEquiv_mk (G : InternalGrading R V ℤ) (U : Submodule R V)
    (hU : SetLike.IsHomogeneous G.piece U) (a : SignedSym G) :
    quotientSubmoduleAlgEquiv G U hU (Ideal.Quotient.mk (submoduleIdeal G U).asIdeal a) =
      map G (G.quotient U hU) U.mkQ (G.isHomogeneous_mkQ U hU) a :=
  (rfl)

/-- The inverse `(quotientSubmoduleAlgEquiv G U hU).symm` sends the quotient generator
`Submodule.Quotient.mk v` to the coset of `generator G v`. -/
@[simp, grind =]
theorem quotientSubmoduleAlgEquiv_symm_generator_mk (G : InternalGrading R V ℤ)
    (U : Submodule R V) (hU : SetLike.IsHomogeneous G.piece U) (v : V) :
    (quotientSubmoduleAlgEquiv G U hU).symm
        (generator (G.quotient U hU) (Submodule.Quotient.mk v)) =
      Ideal.Quotient.mk (submoduleIdeal G U).asIdeal (generator G v) := by
  apply (quotientSubmoduleAlgEquiv G U hU).injective
  simp [← Submodule.mkQ_apply]

/-- The inverse `(quotientSubmoduleAlgEquiv G U hU).symm` sends the quotient generator `U.mkQ v` to
the coset of `generator G v`. -/
@[grind =]
theorem quotientSubmoduleAlgEquiv_symm_generator_mkQ (G : InternalGrading R V ℤ)
    (U : Submodule R V) (hU : SetLike.IsHomogeneous G.piece U) (v : V) :
    (quotientSubmoduleAlgEquiv G U hU).symm (generator (G.quotient U hU) (U.mkQ v)) =
      Ideal.Quotient.mk (submoduleIdeal G U).asIdeal (generator G v) := by
  apply (quotientSubmoduleAlgEquiv G U hU).injective
  simp

end QuotientSubmodule
/-! ### 5. Universal coproduct property on arbitrary direct sums -/

section DirectSumCoproduct

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

/-- Each external direct-sum summand inclusion `DirectSum.lof R ι V i` is homogeneous of degree `0`
from `G i` to `InternalGrading.directSum G`. -/
theorem isHomogeneous_lof (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) :
    LinearMap.IsHomogeneous (DirectSum.lof R ι V i)
      (G i).piece (InternalGrading.directSum G).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [add_zero, InternalGrading.directSum_piece]
    exact InternalGrading.lof_mem_directSumPiece G p i ⟨x, hx⟩

/-- The canonical graded `R`-algebra summand inclusion
`signedSymPiece (G i) →ₐᵍ[R] signedSymPiece (InternalGrading.directSum G)` induced by
`DirectSum.lof R ι V i`. -/
noncomputable def gradedLof (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) :
    signedSymPiece (G i) →ₐᵍ[R] signedSymPiece (InternalGrading.directSum G) :=
  gradedMap (G i) (InternalGrading.directSum G) (DirectSum.lof R ι V i) (isHomogeneous_lof G i)

/-- Explicit definition of `PaperLib.SignedSym.gradedLof`. -/
theorem gradedLof_def (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) :
    gradedLof G i =
      gradedMap (G i) (InternalGrading.directSum G) (DirectSum.lof R ι V i)
        (isHomogeneous_lof G i) :=
  (rfl)

/-- The canonical `R`-algebra summand inclusion
`SignedSym (G i) →ₐ[R] SignedSym (InternalGrading.directSum G)` induced by
`DirectSum.lof R ι V i`. -/
noncomputable def lofAlgHom (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) :
    SignedSym (G i) →ₐ[R] SignedSym (InternalGrading.directSum G) :=
  map (G i) (InternalGrading.directSum G) (DirectSum.lof R ι V i) (isHomogeneous_lof G i)

/-- Explicit definition of `PaperLib.SignedSym.lofAlgHom`. -/
theorem lofAlgHom_def (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) :
    lofAlgHom G i =
      map (G i) (InternalGrading.directSum G) (DirectSum.lof R ι V i) (isHomogeneous_lof G i) :=
  (rfl)

/-- Evaluating `gradedLof G i` agrees with `lofAlgHom G i`. -/
@[simp, grind =]
theorem gradedLof_apply (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) (a : SignedSym (G i)) :
    gradedLof G i a = lofAlgHom G i a := by
  rw [gradedLof_def, lofAlgHom_def, gradedMap_apply]

/-- `lofAlgHom G i` maps `generator (G i) x` to
`generator (InternalGrading.directSum G) (DirectSum.lof R ι V i x)`. -/
@[simp, grind =]
theorem lofAlgHom_generator (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) (x : V i) :
    lofAlgHom G i (generator (G i) x) =
      generator (InternalGrading.directSum G) (DirectSum.lof R ι V i x) :=
  map_generator _ _ _ _ x

/-- `gradedLof G i` maps `generator (G i) x` to
`generator (InternalGrading.directSum G) (DirectSum.lof R ι V i x)`. -/
@[grind =]
theorem gradedLof_generator (G : ∀ i, InternalGrading R (V i) ℤ) (i : ι) (x : V i) :
    gradedLof G i (generator (G i) x) =
      generator (InternalGrading.directSum G) (DirectSum.lof R ι V i x) := by
  rw [gradedLof_apply, lofAlgHom_generator]

/-- Homogeneous elements included from summands `i` and `j` supercommute in
`SignedSym (InternalGrading.directSum G)` with the Koszul sign. -/
theorem lofAlgHom_mul_lofAlgHom_of_mem (G : ∀ i, InternalGrading R (V i) ℤ) {i j : ι} {p q : ℤ}
    {a : SignedSym (G i)} {b : SignedSym (G j)}
    (ha : a ∈ signedSymPiece (G i) p) (hb : b ∈ signedSymPiece (G j) q) :
    lofAlgHom G i a * lofAlgHom G j b =
      ((p * q).negOnePow : ℤ) • (lofAlgHom G j b * lofAlgHom G i a) := by
  have ha' : lofAlgHom G i a ∈ signedSymPiece (InternalGrading.directSum G) p := by
    rw [lofAlgHom_def]
    simpa only [add_zero, AlgHom.toLinearMap_apply] using
      (isHomogeneous_map (G i) (InternalGrading.directSum G)
        (DirectSum.lof R ι V i) (isHomogeneous_lof G i)).map_mem ha
  have hb' : lofAlgHom G j b ∈ signedSymPiece (InternalGrading.directSum G) q := by
    rw [lofAlgHom_def]
    simpa only [add_zero, AlgHom.toLinearMap_apply] using
      (isHomogeneous_map (G j) (InternalGrading.directSum G)
        (DirectSum.lof R ι V j) (isHomogeneous_lof G j)).map_mem hb
  rw [Int.negOnePow_def, ← Units.smul_def]
  exact mul_eq_uzpow_smul_mul (InternalGrading.directSum G) ha' hb'

private theorem directSum_toModule_koszul (G : ∀ i, InternalGrading R (V i) ℤ)
    {A : Type*} [Ring A] [Algebra R A]
    (Φ : ∀ i, SignedSym (G i) →ₐ[R] A)
    (hΦ : ∀ ⦃i j : ι⦄, i ≠ j → ∀ (p q : ℤ) (x : V i) (y : V j),
      x ∈ (G i).piece p → y ∈ (G j).piece q →
        Φ i (generator (G i) x) * Φ j (generator (G j) y) =
          ((p * q).negOnePow : ℤ) • (Φ j (generator (G j) y) * Φ i (generator (G i) x)))
    (p q : ℤ) (x y : ⨁ i, V i)
    (hx : x ∈ (InternalGrading.directSum G).piece p)
    (hy : y ∈ (InternalGrading.directSum G).piece q) :
    DirectSum.toModule R ι A (fun i ↦ (Φ i).toLinearMap.comp (generator (G i))) x *
        DirectSum.toModule R ι A (fun i ↦ (Φ i).toLinearMap.comp (generator (G i))) y =
      ((-1 : ℤˣ) ^ (p * q)) •
        (DirectSum.toModule R ι A (fun i ↦ (Φ i).toLinearMap.comp (generator (G i))) y *
          DirectSum.toModule R ι A (fun i ↦ (Φ i).toLinearMap.comp (generator (G i))) x) := by
  classical
  let f := DirectSum.toModule R ι A fun i ↦ (Φ i).toLinearMap.comp (generator (G i))
  rw [← Int.negOnePow_def, Units.smul_def]
  change f x * f y = ((p * q).negOnePow : ℤ) • (f y * f x)
  rw [InternalGrading.directSum_piece, InternalGrading.mem_directSumPiece_iff] at hx hy
  have expand_z (z : ⨁ i, V i) : f z = ∑ i ∈ z.support, Φ i (generator (G i) (z i)) := by
    conv_lhs => rw [← DFinsupp.sum_single (f := z)]
    rw [DFinsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [DirectSum.single_eq_lof R, DirectSum.toModule_lof, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
  have hterm (i j : ι) :
      Φ i (generator (G i) (x i)) * Φ j (generator (G j) (y j)) =
        ((p * q).negOnePow : ℤ) •
          (Φ j (generator (G j) (y j)) * Φ i (generator (G i) (x i))) := by
    by_cases hij : i = j
    · subst hij
      rw [← map_mul (Φ i), ← map_mul (Φ i),
        generator_mul_generator (G i) (hx i) (hy i), ← Int.negOnePow_def, Units.smul_def,
        map_zsmul]
    · exact hΦ hij p q (x i) (y j) (hx i) (hy j)
  calc
    f x * f y
      = ∑ i ∈ x.support, ∑ j ∈ y.support,
          Φ i (generator (G i) (x i)) * Φ j (generator (G j) (y j)) := by
          rw [expand_z x, expand_z y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i ∈ x.support, ∑ j ∈ y.support,
          ((p * q).negOnePow : ℤ) •
            (Φ j (generator (G j) (y j)) * Φ i (generator (G i) (x i))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = ((p * q).negOnePow : ℤ) •
          ∑ j ∈ y.support, ∑ i ∈ x.support,
            Φ j (generator (G j) (y j)) * Φ i (generator (G i) (x i)) := by
          rw [Finset.sum_comm, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
    _ = ((p * q).negOnePow : ℤ) • (f y * f x) := by
          congr 1
          rw [expand_z y, expand_z x, Finset.sum_mul]
          exact (Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _).symm

/-- **Universal Koszul Coproduct Property on Direct Sums**: for any associative unital `R`-algebra
`A`, restriction along `lofAlgHom G i` defines an equivalence between `R`-algebra homomorphisms
`SignedSym (InternalGrading.directSum G) →ₐ[R] A` and families `Φ : ∀ i, SignedSym (G i) →ₐ[R] A`
whose homogeneous generator images supercommute across distinct indices `i ≠ j`. -/
noncomputable def directSumAlgHomEquiv (G : ∀ i, InternalGrading R (V i) ℤ) (A : Type*)
    [Ring A] [Algebra R A] :
    (SignedSym (InternalGrading.directSum G) →ₐ[R] A) ≃
      {Φ : ∀ i, SignedSym (G i) →ₐ[R] A //
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (p q : ℤ) (x : V i) (y : V j),
          x ∈ (G i).piece p → y ∈ (G j).piece q →
            Φ i (generator (G i) x) * Φ j (generator (G j) y) =
              ((p * q).negOnePow : ℤ) •
                (Φ j (generator (G j) y) * Φ i (generator (G i) x))} where
  toFun ψ := ⟨fun i ↦ ψ.comp (lofAlgHom G i), fun i j _ p q x y hx hy ↦ by
    simp only [AlgHom.comp_apply, lofAlgHom_generator]
    rw [← map_mul ψ, ← map_mul ψ, ← map_zsmul ψ, ← Units.smul_def, Int.negOnePow_def]
    exact congrArg ψ (generator_mul_generator (InternalGrading.directSum G)
      (by rw [InternalGrading.directSum_piece]
          exact InternalGrading.lof_mem_directSumPiece G p i ⟨x, hx⟩)
      (by rw [InternalGrading.directSum_piece]
          exact InternalGrading.lof_mem_directSumPiece G q j ⟨y, hy⟩))⟩
  invFun Φ := lift (InternalGrading.directSum G)
    (DirectSum.toModule R ι A fun i ↦ (Φ.1 i).toLinearMap.comp (generator (G i)))
    (by exact directSum_toModule_koszul G Φ.1 Φ.2)
  left_inv ψ := by
    apply hom_ext
    intro v
    rw [lift_generator]
    have hlin : DirectSum.toModule R ι A
        (fun i ↦ ((ψ.comp (lofAlgHom G i)).toLinearMap).comp (generator (G i))) =
        ψ.toLinearMap.comp (generator (InternalGrading.directSum G)) := by
      refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_
      simp
    exact LinearMap.congr_fun hlin v
  right_inv Φ := by
    refine Subtype.ext (funext fun i ↦ hom_ext (G i) fun x ↦ ?_)
    simp

/-- Defining equation for the underlying family `(directSumAlgHomEquiv G A ψ).1`. -/
theorem directSumAlgHomEquiv_def (G : ∀ i, InternalGrading R (V i) ℤ) {A : Type*}
    [Ring A] [Algebra R A] (ψ : SignedSym (InternalGrading.directSum G) →ₐ[R] A) :
    (directSumAlgHomEquiv G A ψ).1 = fun i ↦ ψ.comp (lofAlgHom G i) :=
  (rfl)

/-- The `i`-th component of `directSumAlgHomEquiv G A ψ` is `ψ.comp (lofAlgHom G i)`. -/
@[simp, grind =]
theorem directSumAlgHomEquiv_apply (G : ∀ i, InternalGrading R (V i) ℤ) {A : Type*}
    [Ring A] [Algebra R A] (ψ : SignedSym (InternalGrading.directSum G) →ₐ[R] A) (i : ι) :
    (directSumAlgHomEquiv G A ψ).1 i = ψ.comp (lofAlgHom G i) :=
  (rfl)

/-- Evaluating `(directSumAlgHomEquiv G A).symm Φ` on `lofAlgHom G i a` recovers `Φ.1 i a`. -/
@[simp, grind =]
theorem directSumAlgHomEquiv_symm_apply_lof (G : ∀ i, InternalGrading R (V i) ℤ) {A : Type*}
    [Ring A] [Algebra R A]
    (Φ : {Φ : ∀ i, SignedSym (G i) →ₐ[R] A //
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ (p q : ℤ) (x : V i) (y : V j),
        x ∈ (G i).piece p → y ∈ (G j).piece q →
          Φ i (generator (G i) x) * Φ j (generator (G j) y) =
            ((p * q).negOnePow : ℤ) • (Φ j (generator (G j) y) * Φ i (generator (G i) x))})
    (i : ι) (a : SignedSym (G i)) :
    (directSumAlgHomEquiv G A).symm Φ (lofAlgHom G i a) = Φ.1 i a := by
  have h : ((directSumAlgHomEquiv G A) ((directSumAlgHomEquiv G A).symm Φ)).1 i = Φ.1 i :=
    congrFun (congrArg Subtype.val ((directSumAlgHomEquiv G A).apply_symm_apply Φ)) i
  exact AlgHom.congr_fun h a

/-- Evaluating `(directSumAlgHomEquiv G A).symm Φ` on the direct-sum summand generator
`DirectSum.lof R ι V i x` recovers `Φ.1 i (generator (G i) x)`. -/
@[simp, grind =]
theorem directSumAlgHomEquiv_symm_apply_generator_lof (G : ∀ i, InternalGrading R (V i) ℤ)
    {A : Type*} [Ring A] [Algebra R A]
    (Φ : {Φ : ∀ i, SignedSym (G i) →ₐ[R] A //
      ∀ ⦃i j : ι⦄, i ≠ j → ∀ (p q : ℤ) (x : V i) (y : V j),
        x ∈ (G i).piece p → y ∈ (G j).piece q →
          Φ i (generator (G i) x) * Φ j (generator (G j) y) =
            ((p * q).negOnePow : ℤ) • (Φ j (generator (G j) y) * Φ i (generator (G i) x))})
    (i : ι) (x : V i) :
    (directSumAlgHomEquiv G A).symm Φ
        (generator (InternalGrading.directSum G) (DirectSum.lof R ι V i x)) =
      Φ.1 i (generator (G i) x) := by
  rw [← lofAlgHom_generator, directSumAlgHomEquiv_symm_apply_lof]

end DirectSumCoproduct
/-! ### 6. Non-vacuity and non-tautology witnesses -/

section Witnesses

private def oddWitnessMat0 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then 1
    else if i = 3 ∧ j = 2 then 1
    else 0

private def oddWitnessMat1 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if i = 2 ∧ j = 0 then 1
    else if i = 3 ∧ j = 1 then -1
    else 0

private theorem oddWitnessMat0_sq : oddWitnessMat0 * oddWitnessMat0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem oddWitnessMat1_sq : oddWitnessMat1 * oddWitnessMat1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem oddWitnessMat0_mul_mat1 :
    oddWitnessMat0 * oddWitnessMat1 = -(oddWitnessMat1 * oddWitnessMat0) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem oddWitnessMat1_mul_mat0 :
    oddWitnessMat1 * oddWitnessMat0 = -(oddWitnessMat0 * oddWitnessMat1) := by
  rw [oddWitnessMat0_mul_mat1, neg_neg]

private theorem oddWitnessMat0_mul_mat1_entry :
    (oddWitnessMat0 * oddWitnessMat1) 3 0 = 1 ∧ (oddWitnessMat1 * oddWitnessMat0) 3 0 = -1 := by
  decide

private noncomputable def oddWitnessLinearMap :
    (Fin 2 →₀ ℤ) →ₗ[ℤ] Matrix (Fin 4) (Fin 4) ℤ :=
  (LinearMap.toSpanSingleton ℤ _ oddWitnessMat0).comp (Finsupp.lapply 0) +
    (LinearMap.toSpanSingleton ℤ _ oddWitnessMat1).comp (Finsupp.lapply 1)

private theorem oddWitnessLinearMap_koszul (p q : ℤ) (x y : Fin 2 →₀ ℤ)
    (hx : x ∈ (InternalGrading.finsupp ℤ (fun _ : Fin 2 ↦ (1 : ℤ))).piece p)
    (hy : y ∈ (InternalGrading.finsupp ℤ (fun _ : Fin 2 ↦ (1 : ℤ))).piece q) :
    oddWitnessLinearMap x * oddWitnessLinearMap y =
      ((-1 : ℤˣ) ^ (p * q)) • (oddWitnessLinearMap y * oddWitnessLinearMap x) := by
  rw [← Int.negOnePow_def, Units.smul_def]
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hy0 : y = 0
    · simp [hy0]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy0
      have hp : (1 : ℤ) = p :=
        (InternalGrading.mem_finsupp_piece_iff.1 hx) i (Finsupp.mem_support_iff.mp hi)
      have hq : (1 : ℤ) = q :=
        (InternalGrading.mem_finsupp_piece_iff.1 hy) j (Finsupp.mem_support_iff.mp hj)
      subst hp; subst hq
      have hval (z : Fin 2 →₀ ℤ) :
          oddWitnessLinearMap z = z 0 • oddWitnessMat0 + z 1 • oddWitnessMat1 := rfl
      rw [hval x, hval y]
      simp only [one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, oddWitnessMat0_sq, oddWitnessMat1_sq,
        smul_zero, add_zero, zero_add, oddWitnessMat1_mul_mat0, smul_neg, neg_add_rev]
      rw [smul_comm (y 1) (x 0), smul_comm (y 0) (x 1)]
      abel

/-- Non-vacuity and non-tautology witness on `Fin 2 →₀ ℤ` concentrated in odd degree `1`:
`SignedSym G` is noncommutative (`∃ a b, a * b ≠ b * a`), while `koszulCommutatorIdeal G` is both
proper (`≠ ⊤`) and nonzero (`≠ ⊥`). -/
theorem exists_odd_finsupp_mul_ne_and_koszulCommutatorIdeal_nontrivial :
    let G : InternalGrading ℤ (Fin 2 →₀ ℤ) ℤ := InternalGrading.finsupp ℤ (fun _ ↦ (1 : ℤ))
    (∃ a b : SignedSym G, a * b ≠ b * a) ∧
      koszulCommutatorIdeal G ≠ ⊤ ∧ koszulCommutatorIdeal G ≠ ⊥ := by
  intro G
  refine ⟨?_, koszulCommutatorIdeal_ne_top G, ?_⟩
  · refine ⟨generator G (Finsupp.single 0 1), generator G (Finsupp.single 1 1), fun hcomm ↦ ?_⟩
    let φ := lift G oddWitnessLinearMap oddWitnessLinearMap_koszul
    have hmat := congrArg φ hcomm
    have hφ0 : φ (generator G (Finsupp.single 0 1)) = oddWitnessMat0 := by
      simp [φ, oddWitnessLinearMap]
    have hφ1 : φ (generator G (Finsupp.single 1 1)) = oddWitnessMat1 := by
      simp [φ, oddWitnessLinearMap]
    rw [map_mul, map_mul, hφ0, hφ1] at hmat
    have hent := congrFun (congrFun hmat 3) 0
    have h1 := oddWitnessMat0_mul_mat1_entry
    omega
  · intro hbot
    let e0 : Fin 2 →₀ ℤ := Finsupp.single 0 1
    have he0 : e0 ∈ G.piece 1 := InternalGrading.single_mem_finsupp_piece 0 1
    have hmem : TensorAlgebra.ι ℤ e0 * TensorAlgebra.ι ℤ e0 -
        (((1 * 1 : ℤ).negOnePow : ℤ) • (TensorAlgebra.ι ℤ e0 * TensorAlgebra.ι ℤ e0)) ∈
        koszulCommutatorIdeal G := by
      rw [← genKoszulIdeal_eq_koszulCommutatorIdeal]
      exact ι_mul_ι_sub_mem_genKoszulIdeal G he0 he0
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    let f : (Fin 2 →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply 0
    have heval := congrArg (TensorAlgebra.lift ℤ f) hmem
    simp only [one_mul, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_neg_eq_add, map_add, map_mul, TensorAlgebra.lift_ι_apply, map_zero, f, e0,
      Finsupp.lapply_apply, Finsupp.single_eq_same] at heval
    omega

/-- Non-vacuity witness on `Fin 2 →₀ R` concentrated in even degree `2` over any nontrivial
commutative ring `R`: `SignedSym G` is nontrivial with distinct generators and globally commutative
multiplication (`∀ a b, a * b = b * a`). -/
theorem even_finsupp_nontrivial_and_forall_mul_comm (R : Type*) [CommRing R] [Nontrivial R] :
    let G : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (2 : ℤ))
    Nontrivial (SignedSym G) ∧
      generator G (Finsupp.single 0 1) ≠ generator G (Finsupp.single 1 1) ∧
      ∀ a b : SignedSym G, a * b = b * a := by
  intro G
  refine ⟨inferInstance, ?_, ?_⟩
  · intro heq
    let f : (Fin 2 →₀ R) →ₗ[R] R := Finsupp.lapply 0
    have hf : ∀ (p q : ℤ) (x y : Fin 2 →₀ R), x ∈ G.piece p → y ∈ G.piece q →
        f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x) := by
      intro p q x y hx _
      by_cases hx0 : x = 0
      · simp [hx0]
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
        have hp : (2 : ℤ) = p :=
          (InternalGrading.mem_finsupp_piece_iff.1 hx) i (Finsupp.mem_support_iff.mp hi)
        subst hp
        rw [← Int.negOnePow_def, Int.negOnePow_even _ ⟨q, by ring⟩]
        simp [mul_comm]
    have heval := congrArg (lift G f hf) heq
    simp [f] at heval
  · rw [forall_mul_comm_iff_generator_odd]
    intro p _ hp _ x hx _ _
    have hx0 : x = 0 := by
      by_contra hx0
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
      have hp2 : (2 : ℤ) = p :=
        (InternalGrading.mem_finsupp_piece_iff.1 hx) i (Finsupp.mem_support_iff.mp hi)
      subst hp2
      exact (Int.not_odd_iff_even.mpr ⟨1, rfl⟩) hp
    simp [hx0]

end Witnesses

end PaperLib.SignedSym
