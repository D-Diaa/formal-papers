module

public import PaperLib.Analysis.CStarAlgebra.IdealLattice
public import PaperLib.Analysis.CStarAlgebra.RealRankZero
public import PaperLib.Topology.Hyperspace.Chabauty

/-!
# Closed Two-Sided Ideals, Murphy's Intersection Theorem, and the Fell Topology

This module develops the complete lattice and topological theory of norm-closed two-sided ideals
`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal A` in (possibly non-unital) complex $C^*$-algebras
$A$, establishes Murphy's primitive-ideal intersection theorem
(`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.sInf_primIdeal_eq`), identifies
`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal A` with the Chabauty–Fell hyperspace
`TopologicalSpace.ChabautyCloseds (CStarAlgebra.PrimIdealSpace A)`
(`PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fellHomeomorph`), proves the commutative
identification for $C(X, \mathbb{C})$ over compact Hausdorff spaces $X$ in any universe, and
provides concrete witnesses on $\mathbb{C}$, $M_2(\mathbb{C})$, and $C(\mathrm{Bool}, \mathbb{C})$.
All results are proved within standard Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal`: bundled norm-closed two-sided ideals of a (possibly
  non-unital) complex $C^*$-algebra `A`, equipped with `SetLike`, `NonUnitalSubringClass`,
  `TwoSidedIdeal.IsClosedTwoSidedIdeal`, `CompleteLattice`, `Inhabited`, and `Nontrivial`
  (when `[Nontrivial A]`).
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.comap`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.comapStarSubalgebra`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.closedIdealSpan`: continuous $*$-homomorphism pullback,
  intersection $I \cap S$ with a closed $*$-subalgebra, and generated closed ideal.
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fell`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.kernel`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fellEquiv`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fellOrderIso`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.instTopologicalSpace`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fellHomeomorph`: the hull-kernel bijection,
  order anti-isomorphism, Chabauty–Fell topology, and Fell homeomorphism.
- `PaperLib.ContinuousMap.closedIdealOfClosed`,
  `PaperLib.ContinuousMap.primIdealSpaceHomeomorph`,
  `PaperLib.ContinuousMap.closedsOrderIsoClosedTwoSidedIdeal`,
  `PaperLib.ContinuousMap.closedTwoSidedIdealHomeomorphChabauty`: point-evaluation primitive
  ideal homeomorphism $X \simeq_t \mathrm{Prim}(C(X, \mathbb{C}))$, Conway's ideal order
  anti-isomorphism, and Fell-to-Chabauty homeomorphism for $C(X, \mathbb{C})$.

## Main results

- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.exists_primIdeal_le_notMem`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.sInf_primIdeal_eq`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.mem_iff_forall_primIdeal`: every closed two-sided
  ideal is the intersection of the primitive ideals containing it.
- `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fell_anti_iff`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fell_injective`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.kernel_fell`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.fell_kernel`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.existsUnique_closedTwoSidedIdeal_fell_eq`,
  `PaperLib.CStarAlgebra.ClosedTwoSidedIdeal.instCompactSpace`: order reversal, hull-kernel
  bijection, and universal compactness of the Fell ideal space.
- `PaperLib.ContinuousMap.isPrimitiveIdeal_ker_eval`: evaluation kernels in $C(X, \mathbb{C})$ are
  primitive.
- `PaperLib.CStarAlgebra.closedTwoSidedIdeal_complex_eq_bot_or_top`,
  `PaperLib.CStarAlgebra.nontrivial_closedTwoSidedIdeal_complex`,
  `PaperLib.CStarAlgebra.existsUnique_primIdeal_complex`,
  `PaperLib.CStarAlgebra.closedTwoSidedIdeal_cstarMatrix_two_eq_bot_or_top`,
  `PaperLib.CStarAlgebra.nontrivial_closedTwoSidedIdeal_cstarMatrix_two`,
  `PaperLib.CStarAlgebra.existsUnique_primIdeal_cstarMatrix_two`,
  `PaperLib.ContinuousMap.closedTwoSidedIdeal_bool_classification`: explicit witnesses on
  $\mathbb{C}$, $M_2(\mathbb{C})$, and $C(\mathrm{Bool}, \mathbb{C})$.

## References

- J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, vol. 96,
  Springer, New York, 1985 (2nd ed., 1990), Chapter VII.8 (`DOI: 10.1007/978-1-4757-3828-5`).
- K. R. Davidson, *$C^*$-Algebras by Example*, Fields Institute Monographs, vol. 6,
  American Mathematical Society, Providence, RI, 1996 (`DOI: 10.1090/fim/006`).
- J. M. G. Fell, *The structure of algebras of operator fields*, Acta Mathematica **106** (1961),
  no. 3–4, 233–280 (`DOI: 10.1007/bf02545788`).
- J. M. G. Fell, *A Hausdorff topology for the closed subsets of a locally compact non-Hausdorff
  space*, Proceedings of the American Mathematical Society **13** (1962), no. 3, 472–476
  (`DOI: 10.1090/s0002-9939-1962-0139135-6`).
- G. J. Murphy, *$C^*$-Algebras and Operator Theory*, Academic Press, Boston, 1990,
  Theorems 3.1.3, 5.4.2, 5.4.6, 5.4.7.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace PaperLib

namespace CStarAlgebra

open _root_.CStarAlgebra

/-! ### Section 1: Closed Two-Sided Ideals and Lattice Operations -/

/-- A norm-closed two-sided ideal of a (possibly non-unital) complex $C^*$-algebra `A`. -/
@[ext]
structure ClosedTwoSidedIdeal (A : Type*) [NonUnitalCStarAlgebra A] where
  /-- The underlying algebraic two-sided ideal. -/
  toTwoSidedIdeal : TwoSidedIdeal A
  /-- Witness that the underlying set is norm-closed in `A`. -/
  isClosed' : IsClosed (toTwoSidedIdeal : Set A)

namespace ClosedTwoSidedIdeal

section CarrierLattice

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- `SetLike` instance identifying a closed two-sided ideal with its underlying subset of `A`. -/
instance instSetLike : SetLike (ClosedTwoSidedIdeal A) A where
  coe I := (I.toTwoSidedIdeal : Set A)
  coe_injective I J h := by cases I; cases J; congr; exact SetLike.coe_injective h

/-- Extracting `toTwoSidedIdeal` is injective. -/
theorem toTwoSidedIdeal_injective :
    Function.Injective (toTwoSidedIdeal : ClosedTwoSidedIdeal A → TwoSidedIdeal A) :=
  fun _ _ h ↦ ClosedTwoSidedIdeal.ext h

@[simp, grind =]
theorem coe_toTwoSidedIdeal (I : ClosedTwoSidedIdeal A) : (I.toTwoSidedIdeal : Set A) = I := rfl

@[simp, grind =]
theorem coe_mk (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    ((⟨I, hI⟩ : ClosedTwoSidedIdeal A) : Set A) = I := rfl

@[simp, grind =]
theorem mem_toTwoSidedIdeal {I : ClosedTwoSidedIdeal A} {a : A} :
    a ∈ I.toTwoSidedIdeal ↔ a ∈ I := Iff.rfl

@[simp, grind =]
theorem mem_mk {I : TwoSidedIdeal A} {hI : IsClosed (I : Set A)} {a : A} :
    a ∈ (⟨I, hI⟩ : ClosedTwoSidedIdeal A) ↔ a ∈ I := Iff.rfl

/-- Recovering `toTwoSidedIdeal` from `ClosedTwoSidedIdeal.mk`. -/
theorem toTwoSidedIdeal_mk (I : TwoSidedIdeal A) (hI : IsClosed (I : Set A)) :
    (⟨I, hI⟩ : ClosedTwoSidedIdeal A).toTwoSidedIdeal = I := rfl

/-- The underlying set of a `ClosedTwoSidedIdeal` is norm-closed. -/
theorem isClosed (I : ClosedTwoSidedIdeal A) : IsClosed (I : Set A) := I.isClosed'

/-- Typeclass witness that `I.toTwoSidedIdeal` is norm-closed in `A`. -/
instance isClosed_toTwoSidedIdeal (I : ClosedTwoSidedIdeal A) :
    IsClosed (I.toTwoSidedIdeal : Set A) := I.isClosed'

/-- `NonUnitalSubringClass` instance for `ClosedTwoSidedIdeal A`. -/
@[expose]
instance instNonUnitalSubringClass : NonUnitalSubringClass (ClosedTwoSidedIdeal A) A where
  add_mem {I} _ _ hx hy := I.toTwoSidedIdeal.add_mem hx hy
  zero_mem I := I.toTwoSidedIdeal.zero_mem
  neg_mem {I} _ hx := I.toTwoSidedIdeal.neg_mem hx
  mul_mem {I} _ _ _ hy := I.toTwoSidedIdeal.mul_mem_left _ _ hy

/-- Every `ClosedTwoSidedIdeal A` satisfies `TwoSidedIdeal.IsClosedTwoSidedIdeal`. -/
@[expose]
instance instIsClosedTwoSidedIdeal (I : ClosedTwoSidedIdeal A) :
    TwoSidedIdeal.IsClosedTwoSidedIdeal I where
  isClosed := I.isClosed'
  mul_mem_left a _ hx := I.toTwoSidedIdeal.mul_mem_left a _ hx
  mul_mem_right _ b hx := I.toTwoSidedIdeal.mul_mem_right _ b hx

/-- Left ideal absorption for `ClosedTwoSidedIdeal A`. -/
theorem mul_mem_left (I : ClosedTwoSidedIdeal A) (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I :=
  I.toTwoSidedIdeal.mul_mem_left a x hx

/-- Right ideal absorption for `ClosedTwoSidedIdeal A`. -/
theorem mul_mem_right (I : ClosedTwoSidedIdeal A) {x : A} (b : A) (hx : x ∈ I) : x * b ∈ I :=
  I.toTwoSidedIdeal.mul_mem_right x b hx

/-- Closedness of a `ClosedTwoSidedIdeal` under `star`. -/
theorem star_mem (I : ClosedTwoSidedIdeal A) {a : A} (ha : a ∈ I) : star a ∈ I :=
  I.toTwoSidedIdeal.star_mem_of_isClosed ha

@[simp, grind =]
theorem star_mem_iff {I : ClosedTwoSidedIdeal A} {a : A} : star a ∈ I ↔ a ∈ I :=
  I.toTwoSidedIdeal.star_mem_iff_of_isClosed

/-- Closedness of a `ClosedTwoSidedIdeal` under complex scalar multiplication. -/
theorem smul_mem (I : ClosedTwoSidedIdeal A) (c : ℂ) {a : A} (ha : a ∈ I) : c • a ∈ I :=
  I.toTwoSidedIdeal.smul_mem_of_isClosed c ha

/-- Complete lattice structure on `ClosedTwoSidedIdeal A` ordered by subset inclusion. -/
instance instCompleteLattice : CompleteLattice (ClosedTwoSidedIdeal A) where
  __ := PartialOrder.ofSetLike (ClosedTwoSidedIdeal A)
  bot := ⟨⊥, by
    have h : ((⊥ : TwoSidedIdeal A) : Set A) = {0} := TwoSidedIdeal.coe_bot A
    exact h ▸ isClosed_singleton⟩
  bot_le I a ha := ((TwoSidedIdeal.mem_bot A).mp ha).symm ▸ I.toTwoSidedIdeal.zero_mem
  top := ⟨⊤, TwoSidedIdeal.coe_top A ▸ isClosed_univ⟩
  le_top _ _ _ := trivial
  inf I J := ⟨I.toTwoSidedIdeal ⊓ J.toTwoSidedIdeal, by
    have h : ((I.toTwoSidedIdeal ⊓ J.toTwoSidedIdeal : TwoSidedIdeal A) : Set A) =
        (I : Set A) ∩ J := rfl
    exact h ▸ I.isClosed'.inter J.isClosed'⟩
  inf_le_left I J := inf_le_left (a := I.toTwoSidedIdeal) (b := J.toTwoSidedIdeal)
  inf_le_right I J := inf_le_right (a := I.toTwoSidedIdeal) (b := J.toTwoSidedIdeal)
  le_inf _ _ _ h₁ h₂ := @le_inf (TwoSidedIdeal A) _ _ _ _ h₁ h₂
  sup I J :=
    ⟨I.toTwoSidedIdeal ⊔ J.toTwoSidedIdeal,
      TwoSidedIdeal.isClosed_sup I.toTwoSidedIdeal J.toTwoSidedIdeal⟩
  le_sup_left I J := le_sup_left (a := I.toTwoSidedIdeal) (b := J.toTwoSidedIdeal)
  le_sup_right I J := le_sup_right (a := I.toTwoSidedIdeal) (b := J.toTwoSidedIdeal)
  sup_le _ _ _ h₁ h₂ := @sup_le (TwoSidedIdeal A) _ _ _ _ h₁ h₂
  sInf S := ⟨sInf (toTwoSidedIdeal '' S), by
    have h : ((sInf (toTwoSidedIdeal '' S) : TwoSidedIdeal A) : Set A) =
        ⋂ I ∈ S, (I : Set A) := by
      ext a
      simp only [SetLike.mem_coe, TwoSidedIdeal.mem_sInf, Set.mem_image, Set.mem_iInter]
      exact ⟨fun h I hI ↦ h I.toTwoSidedIdeal ⟨I, hI, rfl⟩,
        fun h _ ⟨I, hI, hEq⟩ ↦ hEq ▸ h I hI⟩
    exact h ▸ isClosed_biInter fun I _ ↦ I.isClosed'⟩
  isGLB_sInf S :=
    ⟨fun I hI ↦ sInf_le (s := toTwoSidedIdeal '' S) ⟨I, hI, rfl⟩,
     fun _ hI ↦ le_sInf (s := toTwoSidedIdeal '' S) (by rintro _ ⟨J, hJ, rfl⟩; exact hI hJ)⟩
  sSup S :=
    ⟨(sSup (toTwoSidedIdeal '' S)).topologicalClosure,
      TwoSidedIdeal.isClosed_topologicalClosure _⟩
  isLUB_sSup S :=
    ⟨fun I hI ↦
      (le_sSup (s := toTwoSidedIdeal '' S) ⟨I, hI, rfl⟩).trans
        (TwoSidedIdeal.le_topologicalClosure _),
     fun J hJ ↦ (TwoSidedIdeal.topologicalClosure_le_iff _ _ J.isClosed').mpr <|
      sSup_le (s := toTwoSidedIdeal '' S) (by rintro _ ⟨I, hI, rfl⟩; exact hJ hI)⟩

/-- Default element of `ClosedTwoSidedIdeal A`, given by the zero ideal `⊥`. -/
instance instInhabited : Inhabited (ClosedTwoSidedIdeal A) := ⟨⊥⟩

/-- Whenever `A` is nontrivial, `ClosedTwoSidedIdeal A` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial [Nontrivial A] : Nontrivial (ClosedTwoSidedIdeal A) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨⟨⊥, ⊤, fun h ↦ ha ?_⟩⟩
  exact (TwoSidedIdeal.mem_bot A).mp <|
    (congrArg (fun I : ClosedTwoSidedIdeal A ↦ a ∈ I) h).mpr trivial

/-- Order characterization on `ClosedTwoSidedIdeal A` by subset inclusion. -/
theorem le_iff {I J : ClosedTwoSidedIdeal A} : I ≤ J ↔ (I : Set A) ⊆ J := Iff.rfl

@[simp, grind =] theorem toTwoSidedIdeal_le_iff {I J : ClosedTwoSidedIdeal A} :
    I.toTwoSidedIdeal ≤ J.toTwoSidedIdeal ↔ I ≤ J := Iff.rfl

@[simp, grind =] theorem toTwoSidedIdeal_bot :
    (⊥ : ClosedTwoSidedIdeal A).toTwoSidedIdeal = ⊥ := rfl

@[simp, grind =] theorem toTwoSidedIdeal_top :
    (⊤ : ClosedTwoSidedIdeal A).toTwoSidedIdeal = ⊤ := rfl

@[simp, grind =] theorem toTwoSidedIdeal_inf (I J : ClosedTwoSidedIdeal A) :
    (I ⊓ J).toTwoSidedIdeal = I.toTwoSidedIdeal ⊓ J.toTwoSidedIdeal := rfl

@[simp, grind =] theorem toTwoSidedIdeal_sup (I J : ClosedTwoSidedIdeal A) :
    (I ⊔ J).toTwoSidedIdeal = I.toTwoSidedIdeal ⊔ J.toTwoSidedIdeal := rfl

@[simp, grind =] theorem coe_bot : ((⊥ : ClosedTwoSidedIdeal A) : Set A) = {0} := rfl

@[simp, grind =] theorem mem_bot {a : A} : a ∈ (⊥ : ClosedTwoSidedIdeal A) ↔ a = 0 := Iff.rfl

@[simp, grind =] theorem coe_top : ((⊤ : ClosedTwoSidedIdeal A) : Set A) = Set.univ := rfl

@[simp, grind .] theorem mem_top (a : A) : a ∈ (⊤ : ClosedTwoSidedIdeal A) := trivial

@[simp, grind =] theorem coe_inf (I J : ClosedTwoSidedIdeal A) :
    ((I ⊓ J : ClosedTwoSidedIdeal A) : Set A) = (I : Set A) ∩ J := rfl

@[simp, grind =] theorem mem_inf {I J : ClosedTwoSidedIdeal A} {a : A} :
    a ∈ I ⊓ J ↔ a ∈ I ∧ a ∈ J := Iff.rfl

@[simp, grind =] theorem coe_sup (I J : ClosedTwoSidedIdeal A) :
    ((I ⊔ J : ClosedTwoSidedIdeal A) : Set A) = {z : A | ∃ x ∈ I, ∃ y ∈ J, x + y = z} :=
  TwoSidedIdeal.coe_sup_eq I.toTwoSidedIdeal J.toTwoSidedIdeal

@[grind =] theorem mem_sup_iff {I J : ClosedTwoSidedIdeal A} {z : A} :
    z ∈ I ⊔ J ↔ ∃ x ∈ I, ∃ y ∈ J, x + y = z := TwoSidedIdeal.mem_sup

@[simp, grind =]
theorem coe_sInf (S : Set (ClosedTwoSidedIdeal A)) :
    ((sInf S : ClosedTwoSidedIdeal A) : Set A) = ⋂ I ∈ S, (I : Set A) := by
  ext a
  change a ∈ sInf (toTwoSidedIdeal '' S) ↔ _
  simp only [TwoSidedIdeal.mem_sInf, Set.mem_image, Set.mem_iInter]
  exact ⟨fun h I hI ↦ h I.toTwoSidedIdeal ⟨I, hI, rfl⟩,
    fun h _ ⟨I, hI, hEq⟩ ↦ hEq ▸ h I hI⟩

@[simp, grind =]
theorem mem_sInf {S : Set (ClosedTwoSidedIdeal A)} {a : A} : a ∈ sInf S ↔ ∀ I ∈ S, a ∈ I := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

@[simp, grind =]
theorem mem_iInf {ι : Sort*} {f : ι → ClosedTwoSidedIdeal A} {a : A} :
    a ∈ iInf f ↔ ∀ i, a ∈ f i := by
  rw [iInf, mem_sInf, Set.forall_mem_range]

@[simp, grind =]
theorem coe_sSup (S : Set (ClosedTwoSidedIdeal A)) :
    ((sSup S : ClosedTwoSidedIdeal A) : Set A) =
      closure ((sSup (toTwoSidedIdeal '' S) : TwoSidedIdeal A) : Set A) :=
  TwoSidedIdeal.coe_topologicalClosure (sSup (toTwoSidedIdeal '' S))

end CarrierLattice

section Comap

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : B →⋆ₙₐ[ℂ] A)

/-- Pullback of a closed two-sided ideal along a (possibly non-unital) $*$-algebra homomorphism. -/
def comap (I : ClosedTwoSidedIdeal A) : ClosedTwoSidedIdeal B where
  toTwoSidedIdeal := I.toTwoSidedIdeal.comap φ
  isClosed' := by
    have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun b ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ b
    have hset : ((I.toTwoSidedIdeal.comap φ : TwoSidedIdeal B) : Set B) = φ ⁻¹' (I : Set A) :=
      Set.ext fun _ ↦ TwoSidedIdeal.mem_comap φ
    exact hset ▸ I.isClosed'.preimage hcont

/-- Definitional unfolding of `ClosedTwoSidedIdeal.comap`. -/
theorem comap_def (I : ClosedTwoSidedIdeal A) :
    (I.comap φ).toTwoSidedIdeal = I.toTwoSidedIdeal.comap φ := by rfl

@[simp, grind =]
theorem mem_comap {I : ClosedTwoSidedIdeal A} {b : B} :
    b ∈ I.comap φ ↔ φ b ∈ I := TwoSidedIdeal.mem_comap φ

@[simp, grind =]
theorem coe_comap (I : ClosedTwoSidedIdeal A) :
    ((I.comap φ : ClosedTwoSidedIdeal B) : Set B) = φ ⁻¹' (I : Set A) :=
  Set.ext fun _ ↦ mem_comap φ

/-- `ClosedTwoSidedIdeal.comap φ` is monotone. -/
theorem comap_mono {I J : ClosedTwoSidedIdeal A} (h : I ≤ J) : I.comap φ ≤ J.comap φ :=
  fun _ hb ↦ (mem_comap φ).mpr (h ((mem_comap φ).mp hb))

end Comap

section ComapStarSubalgebra

variable {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)]

/-- Pullback of a closed two-sided ideal `I` of a unital $C^*$-algebra `A` to a closed
$*$-subalgebra `S`, representing `I ∩ S` inside `S`. -/
noncomputable def comapStarSubalgebra (I : ClosedTwoSidedIdeal A) : ClosedTwoSidedIdeal S :=
  I.comap S.subtype.toNonUnitalStarAlgHom

/-- Definitional unfolding of `ClosedTwoSidedIdeal.comapStarSubalgebra`. -/
theorem comapStarSubalgebra_def (I : ClosedTwoSidedIdeal A) :
    comapStarSubalgebra S I = I.comap S.subtype.toNonUnitalStarAlgHom := by rfl

@[simp, grind =]
theorem mem_comapStarSubalgebra {I : ClosedTwoSidedIdeal A} {x : S} :
    x ∈ comapStarSubalgebra S I ↔ (x : A) ∈ I :=
  mem_comap S.subtype.toNonUnitalStarAlgHom

@[simp, grind =]
theorem coe_comapStarSubalgebra (I : ClosedTwoSidedIdeal A) :
    ((comapStarSubalgebra S I : ClosedTwoSidedIdeal S) : Set S) = ((↑) : S → A) ⁻¹' (I : Set A) :=
  coe_comap S.subtype.toNonUnitalStarAlgHom I

end ComapStarSubalgebra

section ClosedIdealSpan

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The norm-closed two-sided ideal generated by a subset `s : Set A`. -/
def closedIdealSpan (s : Set A) : ClosedTwoSidedIdeal A where
  toTwoSidedIdeal := (TwoSidedIdeal.span s).topologicalClosure
  isClosed' := TwoSidedIdeal.isClosed_topologicalClosure _

/-- Definitional unfolding of `ClosedTwoSidedIdeal.closedIdealSpan`. -/
theorem closedIdealSpan_def (s : Set A) :
    (closedIdealSpan s).toTwoSidedIdeal = (TwoSidedIdeal.span s).topologicalClosure := by rfl

@[simp, grind =]
theorem coe_closedIdealSpan (s : Set A) :
    (closedIdealSpan s : Set A) = closure (TwoSidedIdeal.span s : Set A) :=
  TwoSidedIdeal.coe_topologicalClosure _

@[simp, grind =]
theorem mem_closedIdealSpan_iff {s : Set A} {a : A} :
    a ∈ closedIdealSpan s ↔ a ∈ closure (TwoSidedIdeal.span s : Set A) :=
  TwoSidedIdeal.mem_topologicalClosure

/-- Every generating subset `s` is contained in `closedIdealSpan s`. -/
theorem subset_closedIdealSpan (s : Set A) : s ⊆ closedIdealSpan s :=
  TwoSidedIdeal.subset_span.trans (TwoSidedIdeal.le_topologicalClosure _)

@[simp, grind =]
theorem closedIdealSpan_le_iff {s : Set A} {I : ClosedTwoSidedIdeal A} :
    closedIdealSpan s ≤ I ↔ s ⊆ I :=
  (TwoSidedIdeal.topologicalClosure_le_iff _ _ I.isClosed').trans TwoSidedIdeal.span_le

/-- Monotonicity of `ClosedTwoSidedIdeal.closedIdealSpan` with respect to set inclusion. -/
theorem closedIdealSpan_mono {s t : Set A} (hst : s ⊆ t) :
    closedIdealSpan s ≤ closedIdealSpan t :=
  closedIdealSpan_le_iff.mpr (hst.trans (subset_closedIdealSpan t))

@[simp]
theorem closedIdealSpan_empty : closedIdealSpan (∅ : Set A) = ⊥ :=
  le_antisymm (closedIdealSpan_le_iff.mpr (Set.empty_subset _)) bot_le

@[simp]
theorem closedIdealSpan_univ : closedIdealSpan (Set.univ : Set A) = ⊤ :=
  top_unique (subset_closedIdealSpan _)

@[simp]
theorem closedIdealSpan_coe (I : ClosedTwoSidedIdeal A) :
    closedIdealSpan (I : Set A) = I :=
  le_antisymm (closedIdealSpan_le_iff.mpr Set.Subset.rfl) (subset_closedIdealSpan _)

end ClosedIdealSpan

/-! ### Section 2: Murphy's Theorem 5.4.7 and the Fell Topology -/

section FellTopology

universe u

private lemma exists_isIrreducible_of_ne_zero {B : Type u} [NonUnitalCStarAlgebra B]
    {b : B} (hb : b ≠ 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)), ρ.IsIrreducible ∧ ρ b ≠ 0 := by
  let inr : B →⋆ₙₐ[ℂ] B⁺¹ := Unitization.inrNonUnitalStarAlgHom ℂ B
  have hbU_ne : inr b ≠ 0 := fun h ↦ hb (Unitization.inr_injective h)
  have : Nontrivial B⁺¹ := ⟨inr b, 0, hbU_ne⟩
  let _ : PartialOrder B⁺¹ := _root_.CStarAlgebra.spectralOrder B⁺¹
  have _ : StarOrderedRing B⁺¹ := _root_.CStarAlgebra.spectralOrderedRing B⁺¹
  obtain ⟨φ, hφ_ext, hφ_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (inr b)
  let ω : B⁺¹ →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ_ext.1
  have hω_ext : ω.toWeakDual ∈ Set.extremePoints ℝ (TauCeti.stateSpace B⁺¹) :=
    (TauCeti.toWeakDual_stateToPositiveLinearMap φ hφ_ext.1).symm ▸ hφ_ext
  have hω_irr : ω.gnsStarAlgHom.IsIrreducible :=
    (PositiveLinearMap.toWeakDual_mem_extremePoints_stateSpace_iff_isIrreducible hω1).mp hω_ext
  let ρ₁ : B⁺¹ →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ω.gnsStarAlgHom.toNonUnitalStarAlgHom
  let ρB : B →⋆ₙₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ρ₁.comp inr
  have hρBb_ne : ρB b ≠ 0 := by
    intro h0
    have hmul0 : ρB (star b * b) = 0 := by rw [map_mul, h0, mul_zero]
    have h1 : ω.gnsStarAlgHom (star (inr b) * inr b) = 0 := by
      change ρ₁ (star (inr b) * inr b) = 0
      rw [← map_star inr b, ← map_mul inr (star b) b]
      exact hmul0
    have hinner : ⟪ω.gnsVector, ω.gnsStarAlgHom (star (inr b) * inr b) ω.gnsVector⟫_ℂ = 0 := by
      rw [h1, zero_apply, inner_zero_right]
    have hval : ⟪ω.gnsVector, ω.gnsStarAlgHom (star (inr b) * inr b) ω.gnsVector⟫_ℂ =
        ω (star (inr b) * inr b) := by
      rw [← ω.inner_gnsVector_coe (star (inr b) * inr b)]
      congr 1
      exact ω.gnsNonUnitalStarAlgHom_apply_gnsVector (star (inr b) * inr b)
    rw [hval] at hinner
    have hnorm : ((‖b‖ ^ 2 : ℝ) : ℂ) = 0 := by
      calc ((‖b‖ ^ 2 : ℝ) : ℂ) = (‖inr b‖ ^ 2 : ℂ) := by
            simp only [inr, Unitization.inrNonUnitalStarAlgHom_apply, Unitization.norm_inr,
              Complex.ofReal_pow]
        _ = φ (star (inr b) * inr b) := hφ_val.symm
        _ = ω (star (inr b) * inr b) := rfl
        _ = 0 := hinner
    exact hb (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hnorm)))
  have hρB_irr : ρB.IsIrreducible := by
    refine ⟨fun h0 ↦ hρBb_ne (by rw [h0]; rfl), fun K hK_closed hK_inv ↦ ?_⟩
    have hK_inv1 : ρ₁.IsInvariantSubspace K := by
      intro x ξ hξ
      have hx_eq : algebraMap ℂ B⁺¹ x.fst + inr x.snd = x := Unitization.ext
        (by simp [inr, Unitization.algebraMap_eq_inl])
        (by simp [inr, Unitization.algebraMap_eq_inl])
      have hmap : ρ₁ x ξ = x.fst • ξ + ρB x.snd ξ := by
        change ω.gnsStarAlgHom x ξ = _
        conv_lhs => rw [← hx_eq]
        rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        rfl
      rw [hmap]
      exact K.add_mem (K.smul_mem x.fst hξ) (hK_inv x.snd ξ hξ)
    exact hω_irr.2 K hK_closed hK_inv1
  exact ⟨ω.GNS, inferInstance, inferInstance, inferInstance, ρB, hρB_irr, hρBb_ne⟩

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- **Murphy's Theorem 5.4.7 (separation form).** For any closed two-sided ideal `I` of a
(possibly non-unital) complex $C^*$-algebra `A` and any element `a ∉ I`, there exists a primitive
ideal `P : PrimIdealSpace A` containing `I` and avoiding `a`. -/
theorem exists_primIdeal_le_notMem {I : ClosedTwoSidedIdeal A} {a : A} (ha : a ∉ I) :
    ∃ P : PrimIdealSpace A, I.toTwoSidedIdeal ≤ P.ideal ∧ a ∉ P.ideal := by
  let π : A →⋆ₙₐ[ℂ] (A ⧸ I.toTwoSidedIdeal) :=
    TwoSidedIdeal.Quotient.mkStarAlgHom I.toTwoSidedIdeal
  have hb_ne : π a ≠ 0 := by
    rw [ne_eq, TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact ha
  obtain ⟨H, _, _, _, ρB, hρB_irr, hρBb_ne⟩ := exists_isIrreducible_of_ne_zero hb_ne
  let ρA : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := ρB.comp π
  have hρA_irr : ρA.IsIrreducible := by
    refine ⟨fun h0 ↦ hρBb_ne (by change ρA a = 0 at *; rw [h0]; rfl), fun K hK_closed hK_inv ↦ ?_⟩
    refine hρB_irr.2 K hK_closed fun y ξ hξ ↦ ?_
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I.toTwoSidedIdeal y
    exact hK_inv x ξ hξ
  refine ⟨⟨TwoSidedIdeal.ker ρA,
      ⟨H, inferInstance, inferInstance, inferInstance, ρA, hρA_irr, rfl⟩⟩, fun x hx ↦ ?_, ?_⟩
  · rw [TwoSidedIdeal.mem_ker]
    have hπx : π x = 0 := by
      rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact hx
    change ρB (π x) = 0
    rw [hπx, map_zero]
  · rw [TwoSidedIdeal.mem_ker]
    exact hρBb_ne

/-- **Murphy's Theorem 5.4.7.** Every closed two-sided ideal `I` of a complex $C^*$-algebra `A`
equals the intersection of all primitive ideals of `A` containing `I`. -/
theorem sInf_primIdeal_eq (I : ClosedTwoSidedIdeal A) :
    I.toTwoSidedIdeal = ⨅ (P : PrimIdealSpace A) (_ : I.toTwoSidedIdeal ≤ P.ideal), P.ideal := by
  refine le_antisymm (le_iInf fun _ ↦ le_iInf fun h ↦ h) fun a ha ↦ ?_
  by_contra haI
  obtain ⟨P, hIP, haP⟩ := exists_primIdeal_le_notMem haI
  have hle1 : (⨅ (P : PrimIdealSpace A) (_ : I.toTwoSidedIdeal ≤ P.ideal), P.ideal) ≤
      ⨅ (_ : I.toTwoSidedIdeal ≤ P.ideal), P.ideal := iInf_le _ P
  have hle2 : (⨅ (_ : I.toTwoSidedIdeal ≤ P.ideal), P.ideal) ≤ P.ideal :=
    iInf_le (fun _ ↦ P.ideal) hIP
  exact haP ((hle1.trans hle2) ha)

/-- Membership in a closed two-sided ideal `I` is detected by primitive ideals containing `I`. -/
theorem mem_iff_forall_primIdeal (I : ClosedTwoSidedIdeal A) {a : A} :
    a ∈ I ↔ ∀ P : PrimIdealSpace A, I.toTwoSidedIdeal ≤ P.ideal → a ∈ P.ideal :=
  ⟨fun ha _ hIP ↦ hIP ha, fun h ↦ by_contra fun ha ↦
    let ⟨P, hIP, haP⟩ := exists_primIdeal_le_notMem ha
    haP (h P hIP)⟩

/-- The **hull** (Fell map) sending a closed two-sided ideal `I` to the closed subset
`{P : PrimIdealSpace A | I.toTwoSidedIdeal ≤ P.ideal}` in `ChabautyCloseds (PrimIdealSpace A)`. -/
def fell (I : ClosedTwoSidedIdeal A) :
    TopologicalSpace.ChabautyCloseds (PrimIdealSpace A) :=
  ⟨⟨{P : PrimIdealSpace A | I.toTwoSidedIdeal ≤ P.ideal}, by
    rw [← isOpen_compl_iff]
    have hcompl : ({P : PrimIdealSpace A | I.toTwoSidedIdeal ≤ P.ideal})ᶜ =
        primOpen I.toTwoSidedIdeal := by
      ext P; simp
    rw [hcompl]
    exact isOpen_primOpen I.toTwoSidedIdeal⟩⟩

/-- Definitional unfolding of `ClosedTwoSidedIdeal.fell`. -/
theorem fell_def (I : ClosedTwoSidedIdeal A) :
    (I.fell : Set (PrimIdealSpace A)) = {P : PrimIdealSpace A | I.toTwoSidedIdeal ≤ P.ideal} := by
  rfl

@[simp, grind =] theorem mem_fell {I : ClosedTwoSidedIdeal A} {P : PrimIdealSpace A} :
    P ∈ I.fell ↔ I.toTwoSidedIdeal ≤ P.ideal := by rfl

@[simp, grind =] theorem coe_fell (I : ClosedTwoSidedIdeal A) :
    (I.fell : Set (PrimIdealSpace A)) = {P : PrimIdealSpace A | I.toTwoSidedIdeal ≤ P.ideal} := by
  rfl

@[simp] theorem fell_bot : (⊥ : ClosedTwoSidedIdeal A).fell = ⊤ :=
  SetLike.ext' <| Set.ext fun P ↦ by simp

@[simp] theorem fell_top : (⊤ : ClosedTwoSidedIdeal A).fell = ⊥ :=
  SetLike.ext' <| Set.ext fun P ↦ by simp [P.isPrimitive.ne_top]

/-- `ClosedTwoSidedIdeal.fell` converts binary suprema of ideals into intersections of hulls. -/
theorem fell_sup (I J : ClosedTwoSidedIdeal A) : (I ⊔ J).fell = I.fell ⊓ J.fell :=
  SetLike.ext' <| Set.ext fun P ↦ by simp [sup_le_iff]

/-- `ClosedTwoSidedIdeal.fell` converts binary intersections of ideals into unions of hulls. -/
theorem fell_inf (I J : ClosedTwoSidedIdeal A) : (I ⊓ J).fell = I.fell ⊔ J.fell :=
  SetLike.ext' <| Set.ext fun P ↦ by
    simp only [TopologicalSpace.ChabautyCloseds.coe_sup, Set.mem_union,
      SetLike.mem_coe, mem_fell, toTwoSidedIdeal_inf]
    exact ⟨fun h ↦ P.isPrimitive.le_or_le_of_inf_le h,
      fun h ↦ h.elim (inf_le_left.trans ·) (inf_le_right.trans ·)⟩

/-- Order-reversing property of the Fell map: `I.fell ≤ J.fell ↔ J ≤ I`. -/
theorem fell_anti_iff {I J : ClosedTwoSidedIdeal A} : I.fell ≤ J.fell ↔ J ≤ I := by
  refine ⟨fun h a haJ ↦ (I.mem_iff_forall_primIdeal).mpr fun P hIP ↦ ?_,
    fun h P hIP ↦ (show J.toTwoSidedIdeal ≤ I.toTwoSidedIdeal from h).trans hIP⟩
  exact ((mem_fell).mp (h ((mem_fell).mpr hIP))) haJ

/-- `ClosedTwoSidedIdeal.fell` is injective. -/
theorem fell_injective :
    Function.Injective (fell : ClosedTwoSidedIdeal A →
      TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :=
  fun _ _ h ↦ le_antisymm (fell_anti_iff.mp h.ge) (fell_anti_iff.mp h.le)

/-- The **kernel** of a closed subset `F` of `PrimIdealSpace A`, given by the intersection
$\bigcap_{P \in F} P$. -/
def kernel (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    ClosedTwoSidedIdeal A :=
  ⨅ (P : PrimIdealSpace A) (_ : P ∈ F), ⟨P.ideal, P.isPrimitive.isClosed⟩

/-- Definitional unfolding of `ClosedTwoSidedIdeal.kernel`. -/
theorem kernel_def (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    kernel F =
      ⨅ (P : PrimIdealSpace A) (_ : P ∈ F), ⟨P.ideal, P.isPrimitive.isClosed⟩ := by
  rfl

@[simp, grind =]
theorem mem_kernel {F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)} {a : A} :
    a ∈ kernel F ↔ ∀ P : PrimIdealSpace A, P ∈ F → a ∈ P.ideal := by
  simp [kernel_def]

@[simp]
theorem kernel_fell (I : ClosedTwoSidedIdeal A) : kernel I.fell = I := by
  ext a; simp [I.mem_iff_forall_primIdeal]

private lemma fell_surjective :
    Function.Surjective (fell : ClosedTwoSidedIdeal A →
      TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) := by
  intro F
  obtain ⟨J₀, hJ₀⟩ := isOpen_primIdealSpace_iff.mp F.isClosed.isOpen_compl
  let I : ClosedTwoSidedIdeal A :=
    ⟨J₀.topologicalClosure, TwoSidedIdeal.isClosed_topologicalClosure J₀⟩
  refine ⟨I, SetLike.ext' <| Set.ext fun P ↦ ?_⟩
  change J₀.topologicalClosure ≤ P.ideal ↔ P ∈ F
  rw [TwoSidedIdeal.topologicalClosure_le_iff J₀ P.ideal P.isPrimitive.isClosed,
    ← not_not (a := J₀ ≤ P.ideal), ← mem_primOpen_iff, ← hJ₀, Set.mem_compl_iff, not_not]
  rfl

@[simp]
theorem fell_kernel (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    (kernel F).fell = F := by
  obtain ⟨I, rfl⟩ := fell_surjective F
  rw [kernel_fell]

/-- **Fell bijection** identifying closed two-sided ideals of `A` with closed subsets of
`PrimIdealSpace A`. -/
def fellEquiv :
    ClosedTwoSidedIdeal A ≃ TopologicalSpace.ChabautyCloseds (PrimIdealSpace A) where
  toFun := fell
  invFun := kernel
  left_inv := kernel_fell
  right_inv := fell_kernel

@[simp, grind =]
theorem fellEquiv_apply (I : ClosedTwoSidedIdeal A) : fellEquiv I = I.fell := by rfl

@[simp, grind =]
theorem fellEquiv_symm_apply (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    fellEquiv.symm F = kernel F := by rfl

/-- Order anti-isomorphism between `ClosedTwoSidedIdeal A` and
`(ChabautyCloseds (PrimIdealSpace A))ᵒᵈ`. -/
def fellOrderIso :
    ClosedTwoSidedIdeal A ≃o (TopologicalSpace.ChabautyCloseds (PrimIdealSpace A))ᵒᵈ where
  toFun I := OrderDual.toDual I.fell
  invFun F := kernel (OrderDual.ofDual F)
  left_inv := kernel_fell
  right_inv F := congrArg OrderDual.toDual (fell_kernel (OrderDual.ofDual F))
  map_rel_iff' {_ _} := fell_anti_iff

@[simp, grind =]
theorem fellOrderIso_apply (I : ClosedTwoSidedIdeal A) :
    fellOrderIso I = OrderDual.toDual I.fell := by rfl

@[simp, grind =]
theorem fellOrderIso_symm_apply (F : (TopologicalSpace.ChabautyCloseds (PrimIdealSpace A))ᵒᵈ) :
    fellOrderIso.symm F = kernel (OrderDual.ofDual F) := by rfl

/-- Every closed subset of `PrimIdealSpace A` is the hull of a unique closed two-sided ideal. -/
theorem existsUnique_closedTwoSidedIdeal_fell_eq
    (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    ∃! I : ClosedTwoSidedIdeal A, I.fell = F :=
  ⟨kernel F, fell_kernel F, fun _ hI ↦ fell_injective (hI.trans (fell_kernel F).symm)⟩

/-- The **Fell topology** on `ClosedTwoSidedIdeal A`, induced from the Chabauty–Fell hyperspace
`ChabautyCloseds (PrimIdealSpace A)` via `ClosedTwoSidedIdeal.fell`. -/
instance instTopologicalSpace : TopologicalSpace (ClosedTwoSidedIdeal A) :=
  TopologicalSpace.induced fell inferInstance

/-- Explicit induced-topology characterization for `ClosedTwoSidedIdeal.instTopologicalSpace`. -/
theorem topologicalSpace_eq_induced :
    (inferInstance : TopologicalSpace (ClosedTwoSidedIdeal A)) =
      TopologicalSpace.induced fell inferInstance := rfl

/-- `ClosedTwoSidedIdeal.fell` is topology-inducing by definition of the Fell topology. -/
theorem isInducing_fell :
    Topology.IsInducing (fell : ClosedTwoSidedIdeal A →
      TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) := ⟨rfl⟩

/-- `ClosedTwoSidedIdeal.fell` is a topological embedding. -/
theorem isEmbedding_fell :
    Topology.IsEmbedding (fell : ClosedTwoSidedIdeal A →
      TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) := ⟨isInducing_fell, fell_injective⟩

/-- `ClosedTwoSidedIdeal.fell` is continuous. -/
theorem continuous_fell :
    Continuous (fell : ClosedTwoSidedIdeal A →
      TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) := isInducing_fell.continuous

/-- **Fell homeomorphism**: `ClosedTwoSidedIdeal A` with the Fell topology is homeomorphic to
`ChabautyCloseds (PrimIdealSpace A)`. -/
def fellHomeomorph :
    ClosedTwoSidedIdeal A ≃ₜ TopologicalSpace.ChabautyCloseds (PrimIdealSpace A) :=
  fellEquiv.toHomeomorphOfIsInducing isInducing_fell

@[simp, grind =]
theorem fellHomeomorph_apply (I : ClosedTwoSidedIdeal A) : fellHomeomorph I = I.fell := by rfl

@[simp, grind =]
theorem fellHomeomorph_symm_apply (F : TopologicalSpace.ChabautyCloseds (PrimIdealSpace A)) :
    fellHomeomorph.symm F = kernel F := by rfl

/-- **Compactness of the Fell ideal space (Fell 1961; Murphy 1990):** for every (possibly
non-unital) complex $C^*$-algebra `A`, `ClosedTwoSidedIdeal A` with the Fell topology is
compact. -/
instance instCompactSpace : CompactSpace (ClosedTwoSidedIdeal A) :=
  fellHomeomorph.isClosedEmbedding.compactSpace

end FellTopology

end ClosedTwoSidedIdeal

end CStarAlgebra

/-! ### Section 3: Commutative `C(X, ℂ)` Ideal Correspondence -/

namespace ContinuousMap

open _root_.PaperLib.CStarAlgebra TopologicalSpace
open _root_.CStarAlgebra

private lemma continuous_chabautyCloseds_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Continuous (fun F : ChabautyCloseds Y ↦
      (⟨F.toCloseds.preimage e.continuous⟩ : ChabautyCloseds X)) := by
  rw [continuous_generateFrom_iff]
  intro S hS
  rw [ChabautyCloseds.chabautySubbasis_def] at hS
  rcases hS with ⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩
  · have hpre : (fun F : ChabautyCloseds Y ↦
        (⟨F.toCloseds.preimage e.continuous⟩ : ChabautyCloseds X)) ⁻¹'
        ChabautyCloseds.chabautyMiss K = ChabautyCloseds.chabautyMiss (e '' K) := by
      ext F
      simp only [Set.mem_preimage, ChabautyCloseds.mem_chabautyMiss,
        ChabautyCloseds.coe_mk, Closeds.coe_preimage, ChabautyCloseds.coe_toCloseds,
        Set.disjoint_left, Set.mem_image]
      exact ⟨fun h y hy ⟨x, hxK, hxy⟩ ↦ h (hxy ▸ hy) (by simpa [hxy] using hxK),
        fun h x hx hxK ↦ h hx ⟨x, hxK, rfl⟩⟩
    rw [hpre]
    exact ChabautyCloseds.isOpen_chabautyMiss (hK.image e.continuous)
  · have hpre : (fun F : ChabautyCloseds Y ↦
        (⟨F.toCloseds.preimage e.continuous⟩ : ChabautyCloseds X)) ⁻¹'
        ChabautyCloseds.chabautyHit U = ChabautyCloseds.chabautyHit (e '' U) := by
      ext F
      simp only [Set.mem_preimage, ChabautyCloseds.mem_chabautyHit,
        ChabautyCloseds.coe_mk, Closeds.coe_preimage, ChabautyCloseds.coe_toCloseds,
        Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
      exact ⟨fun ⟨x, hxF, hxU⟩ ↦ ⟨e x, hxF, x, hxU, rfl⟩,
        fun ⟨y, hyF, x, hxU, hxy⟩ ↦ ⟨x, by simpa [hxy] using hyF, hxU⟩⟩
    rw [hpre]
    exact ChabautyCloseds.isOpen_chabautyHit (e.isOpenMap U hU)

section CompactSpace

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- For any compact space `X : Type u` and point `x : X`, the kernel of point evaluation at `x`
is a primitive ideal of $C(X, \mathbb{C})$. -/
theorem isPrimitiveIdeal_ker_eval (x : X) :
    IsPrimitiveIdeal
      (TwoSidedIdeal.ker (_root_.ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom) := by
  let _ : PartialOrder C(X, ℂ) := _root_.CStarAlgebra.spectralOrder C(X, ℂ)
  have _ : StarOrderedRing C(X, ℂ) := _root_.CStarAlgebra.spectralOrderedRing C(X, ℂ)
  let χ : WeakDual.characterSpace ℂ C(X, ℂ) := WeakDual.CharacterSpace.continuousMapEval X ℂ x
  have hχ_state : (χ : WeakDual ℂ C(X, ℂ)) ∈ TauCeti.stateSpace C(X, ℂ) :=
    TauCeti.characterSpace_subset_stateSpace χ.2
  have hχ_ext :
      (χ : WeakDual ℂ C(X, ℂ)) ∈ Set.extremePoints ℝ (TauCeti.stateSpace C(X, ℂ)) :=
    TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace.mpr χ.2
  let ω : C(X, ℂ) →ₚ[ℂ] ℂ :=
    TauCeti.stateToPositiveLinearMap (χ : WeakDual ℂ C(X, ℂ)) hχ_state
  have hω_irr : ω.gnsStarAlgHom.IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hχ_state).mp hχ_ext
  refine ⟨ω.GNS, inferInstance, inferInstance, inferInstance,
    ω.gnsStarAlgHom.toNonUnitalStarAlgHom, hω_irr, TwoSidedIdeal.ext fun f ↦ ?_⟩
  simp only [TwoSidedIdeal.mem_ker, StarAlgHom.coe_toNonUnitalStarAlgHom,
    _root_.ContinuousMap.evalStarAlgHom_apply]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun v ↦ ω.denseRange_toGNS.induction_on v
      (isClosed_eq (ω.gnsStarAlgHom f).continuous continuous_zero) fun g ↦ ?_
    have hsq : ((‖ω.gnsStarAlgHom f (ω.toGNS g)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have hact : ω.gnsStarAlgHom f (ω.toGNS g) = (ω.toPreGNS (f * g) : ω.GNS) := by
        rw [PositiveLinearMap.toGNS_apply]
        exact (PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe (f := ω) (a := f)
          (b := ω.toPreGNS g)).trans rfl
      rw [hact, UniformSpace.Completion.norm_coe, Complex.ofReal_pow, ω.preGNS_norm_sq,
        ω.ofPreGNS_toPreGNS]
      have hval : ω (star (f * g) * (f * g)) =
          (χ : WeakDual ℂ C(X, ℂ)) (star (f * g) * (f * g)) := rfl
      rw [hval, show (χ : WeakDual ℂ C(X, ℂ)) (star (f * g) * (f * g)) =
          star (f x * g x) * (f x * g x) from rfl, h0, zero_mul, star_zero, zero_mul]
    simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hsq))
  · have hinner : ⟪ω.gnsVector, ω.gnsStarAlgHom f ω.gnsVector⟫_ℂ = 0 := by rw [h0]; simp
    have hval : ⟪ω.gnsVector, ω.gnsStarAlgHom f ω.gnsVector⟫_ℂ = ω f := by
      rw [← ω.inner_gnsVector_coe f]
      congr 1
      exact ω.gnsNonUnitalStarAlgHom_apply_gnsVector f
    rw [hval, TauCeti.stateToPositiveLinearMap_apply] at hinner
    exact (WeakDual.CharacterSpace.continuousMapEval_apply_apply X ℂ x f).symm.trans hinner

/-- The closed two-sided ideal of $C(X, \mathbb{C})$ consisting of all functions vanishing on a
closed subset `A : Closeds X`. -/
noncomputable def closedIdealOfClosed (A : Closeds X) : ClosedTwoSidedIdeal C(X, ℂ) where
  toTwoSidedIdeal := (_root_.ContinuousMap.idealOfSet ℂ (A : Set X)ᶜ).toTwoSided
  isClosed' :=
    (Ideal.coe_toTwoSided (_root_.ContinuousMap.idealOfSet ℂ (A : Set X)ᶜ)).symm ▸
      _root_.ContinuousMap.idealOfSet_closed ℂ (A : Set X)ᶜ

/-- Definitional unfolding of `ContinuousMap.closedIdealOfClosed`. -/
theorem closedIdealOfClosed_def (A : Closeds X) :
    (closedIdealOfClosed A).toTwoSidedIdeal =
      (_root_.ContinuousMap.idealOfSet ℂ (A : Set X)ᶜ).toTwoSided := by rfl

@[simp, grind =]
theorem mem_closedIdealOfClosed {A : Closeds X} {f : C(X, ℂ)} :
    f ∈ closedIdealOfClosed A ↔ ∀ x ∈ A, f x = 0 := by
  change f ∈ (_root_.ContinuousMap.idealOfSet ℂ (A : Set X)ᶜ).toTwoSided ↔ ∀ x ∈ A, f x = 0
  rw [Ideal.mem_toTwoSided, _root_.ContinuousMap.mem_idealOfSet, compl_compl]
  rfl

@[simp, grind =]
theorem coe_closedIdealOfClosed (A : Closeds X) :
    (closedIdealOfClosed A : Set C(X, ℂ)) = {f : C(X, ℂ) | ∀ x ∈ A, f x = 0} :=
  Set.ext fun _ ↦ mem_closedIdealOfClosed

@[simp]
theorem closedIdealOfClosed_bot : closedIdealOfClosed (⊥ : Closeds X) = ⊤ :=
  SetLike.ext fun _ ↦ by
    rw [mem_closedIdealOfClosed]
    exact ⟨fun _ ↦ trivial, fun _ x hx ↦ False.elim <| by
      rw [← SetLike.mem_coe, Closeds.coe_bot] at hx; exact hx⟩

@[simp]
theorem closedIdealOfClosed_top : closedIdealOfClosed (⊤ : Closeds X) = ⊥ :=
  SetLike.ext fun f ↦ by
    rw [mem_closedIdealOfClosed, ClosedTwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ DFunLike.ext _ _ fun x ↦
        h x (by rw [← SetLike.mem_coe, Closeds.coe_top]; trivial),
      fun h x _ ↦ by simp [h]⟩

end CompactSpace

section CompactT2

universe u
variable (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- **Gelfand–Jacobson homeomorphism (universe-polymorphic):** for every compact Hausdorff space
`X : Type u`, `PrimIdealSpace C(X, ℂ)` is homeomorphic to `X` via `x ↦ ker (ev_x)`. -/
noncomputable def primIdealSpaceHomeomorph : X ≃ₜ PrimIdealSpace C(X, ℂ) := by
  let evalKer (x : X) : PrimIdealSpace C(X, ℂ) :=
    ⟨TwoSidedIdeal.ker (_root_.ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom,
      isPrimitiveIdeal_ker_eval x⟩
  have hinj : Function.Injective evalKer := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr hne)
    let g : C(X, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hgx_mem : g ∈ (evalKer x).ideal := by
      rw [TwoSidedIdeal.mem_ker]
      change (f x : ℂ) = 0
      rw [hf0 (Set.mem_singleton x), Pi.zero_apply, Complex.ofReal_zero]
    have hgy_mem : g ∈ (evalKer y).ideal := congrArg PrimIdealSpace.ideal hxy ▸ hgx_mem
    have hgy : g y = 0 := hgy_mem
    simp [g, hf1 (Set.mem_singleton y)] at hgy
  have hsurj : Function.Surjective evalKer := fun P ↦ by
    rcases P.isPrimitive with ⟨H, _, _, _, π, hπ, hPeq⟩
    have hnt : Nontrivial H :=
      (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hπ).1
    have hcomm : π.commutant = ⊥ :=
      (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp hπ).2
    have hscal : ∀ f : C(X, ℂ), ∃ c : ℂ, π f = algebraMap ℂ (H →L[ℂ] H) c := fun f ↦ by
      have hmem : π f ∈ π.commutant := NonUnitalStarAlgHom.mem_commutant_iff.mpr fun g ↦ by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [hcomm, VonNeumannAlgebra.mem_bot] at hmem
      rcases hmem with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    choose χ hχ using hscal
    have hχ_inj : ∀ {c₁ c₂ : ℂ}, algebraMap ℂ (H →L[ℂ] H) c₁ = algebraMap ℂ (H →L[ℂ] H) c₂ →
        c₁ = c₂ := fun {c₁ c₂} h ↦ by
      obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
      have h1 := DFunLike.congr_fun h ξ
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h1
      change c₁ • ξ = c₂ • ξ at h1
      exact smul_left_injective ℂ hξ h1
    have hχ_one : χ 1 = 1 := by
      obtain ⟨f, hf⟩ : ∃ f : C(X, ℂ), χ f ≠ 0 := by
        by_contra h0; push Not at h0
        exact hπ.1 (NonUnitalStarAlgHom.ext fun f ↦ by rw [hχ f, h0 f, map_zero]; rfl)
      exact mul_left_cancel₀ hf <| by
        rw [mul_one]; exact hχ_inj (by rw [map_mul, ← hχ f, ← hχ 1, ← map_mul, mul_one])
    let χ_lin : C(X, ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := χ
          map_add' := fun f g ↦ hχ_inj (by rw [map_add, ← hχ f, ← hχ g, ← hχ (f + g), map_add])
          map_smul' := fun c f ↦ hχ_inj <| by
            rw [← hχ (c • f), map_smul, hχ f, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, smul_smul]
            simp only [RingHom.id_apply, smul_eq_mul] } 1
        fun f ↦ by
          have h1 : ‖algebraMap ℂ (H →L[ℂ] H) (χ f)‖ = ‖χ f‖ := by
            rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
            h1 ▸ (hχ f ▸ NonUnitalStarAlgHom.norm_apply_le π f)
    have hχ_mul (f g : C(X, ℂ)) : χ (f * g) = χ f * χ g :=
      hχ_inj (by rw [map_mul, ← hχ f, ← hχ g, ← hχ (f * g), map_mul])
    have hχ_char : StrongDual.toWeakDual χ_lin ∈ WeakDual.characterSpace ℂ C(X, ℂ) := by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨hχ_one, hχ_mul⟩
    obtain ⟨x, hx⟩ := (WeakDual.CharacterSpace.continuousMapEval_bijective X ℂ).2
      ⟨StrongDual.toWeakDual χ_lin, hχ_char⟩
    refine ⟨x, PrimIdealSpace.ext <| TwoSidedIdeal.ext fun f ↦ ?_⟩
    have hfx : χ f = f x :=
      (congrArg (fun (ψ : WeakDual.characterSpace ℂ C(X, ℂ)) ↦ ψ f) hx).symm.trans
        (WeakDual.CharacterSpace.continuousMapEval_apply_apply X ℂ x f)
    rw [hPeq, TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, StarAlgHom.coe_toNonUnitalStarAlgHom,
      _root_.ContinuousMap.evalStarAlgHom_apply, hχ f, ← hfx]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hχ_inj (by rw [h, map_zero])⟩
  let eBij : X ≃ PrimIdealSpace C(X, ℂ) := Equiv.ofBijective evalKer ⟨hinj, hsurj⟩
  refine Equiv.toHomeomorphOfIsInducing eBij ?_
  rw [Topology.isInducing_iff]
  ext U
  constructor
  · intro hU
    let J : TwoSidedIdeal C(X, ℂ) := (_root_.ContinuousMap.idealOfSet ℂ U).toTwoSided
    have hmemJ (f : C(X, ℂ)) : f ∈ J ↔ ∀ y ∈ Uᶜ, f y = 0 :=
      (Ideal.mem_toTwoSided).trans _root_.ContinuousMap.mem_idealOfSet
    refine ⟨primOpen J, isOpen_primOpen J, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_preimage, mem_primOpen_iff]
    refine ⟨fun hle ↦ by_contra fun hxU ↦ hle fun f hfJ ↦ (hmemJ f).mp hfJ x hxU, fun hxU hle ↦ ?_⟩
    obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
      hU.isClosed_compl (isClosed_singleton (x := x))
      (Set.disjoint_singleton_right.mpr (not_not.mpr hxU))
    let g : C(X, ℂ) := ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have hgx : g x = 0 := hle ((hmemJ g).mpr fun y hy ↦ by simp [g, hφ0 hy])
    simp [g, hφ1 (Set.mem_singleton x)] at hgx
  · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
    have heq : eBij ⁻¹' primOpen J = ⋃ f ∈ (J : Set C(X, ℂ)), {x : X | f x ≠ 0} := by
      ext x; simp only [Set.mem_preimage, mem_primOpen_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hnot ↦ by by_contra h; push Not at h; exact hnot fun f hf ↦ h f hf,
        fun ⟨f, hfJ, hfx⟩ hle ↦ hfx (hle hfJ)⟩
    rw [heq]; exact isOpen_biUnion fun f _ ↦ isOpen_ne.preimage f.continuous

variable {X} in
/-- Definitional ideal formula for `ContinuousMap.primIdealSpaceHomeomorph`. -/
theorem primIdealSpaceHomeomorph_def (x : X) :
    (primIdealSpaceHomeomorph X x).ideal =
      TwoSidedIdeal.ker (_root_.ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom := by
  rfl

variable {X} in
@[simp, grind =]
theorem mem_primIdealSpaceHomeomorph_apply {x : X} {f : C(X, ℂ)} :
    f ∈ (primIdealSpaceHomeomorph X x).ideal ↔ f x = 0 := by rfl

variable {X} in
/-- Evaluation characterization of the inverse of `primIdealSpaceHomeomorph`. -/
theorem mem_iff_apply_primIdealSpaceHomeomorph_symm {P : PrimIdealSpace C(X, ℂ)} {f : C(X, ℂ)} :
    f ∈ P.ideal ↔ f ((primIdealSpaceHomeomorph X).symm P) = 0 := by
  conv_lhs => rw [← (primIdealSpaceHomeomorph X).apply_symm_apply P]
  exact mem_primIdealSpaceHomeomorph_apply

/-- **Conway VII.8 ideal correspondence:** for a compact Hausdorff space `X`, `A ↦ {f | f|_A = 0}`
is an order isomorphism `(Closeds X)ᵒᵈ ≃o ClosedTwoSidedIdeal C(X, ℂ)`. -/
noncomputable def closedsOrderIsoClosedTwoSidedIdeal :
    (Closeds X)ᵒᵈ ≃o ClosedTwoSidedIdeal C(X, ℂ) where
  toFun A := closedIdealOfClosed (OrderDual.ofDual A)
  invFun I := OrderDual.toDual
    ⟨(_root_.ContinuousMap.setOfIdeal I.toTwoSidedIdeal.asIdeal)ᶜ,
      (_root_.ContinuousMap.setOfIdeal_open _).isClosed_compl⟩
  left_inv A := by
    apply OrderDual.ofDual.injective
    apply Closeds.ext
    change (_root_.ContinuousMap.setOfIdeal
      (closedIdealOfClosed (OrderDual.ofDual A)).toTwoSidedIdeal.asIdeal)ᶜ =
      ((OrderDual.ofDual A : Closeds X) : Set X)
    rw [closedIdealOfClosed_def, Ideal.asIdeal_toTwoSided,
      _root_.ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ
        (OrderDual.ofDual A).isClosed.isOpen_compl,
      compl_compl]
  right_inv I := by
    apply ClosedTwoSidedIdeal.ext
    change (closedIdealOfClosed
      ⟨(_root_.ContinuousMap.setOfIdeal I.toTwoSidedIdeal.asIdeal)ᶜ, _⟩).toTwoSidedIdeal =
      I.toTwoSidedIdeal
    rw [closedIdealOfClosed_def, Closeds.coe_mk, compl_compl]
    have hclosed : IsClosed (I.toTwoSidedIdeal.asIdeal : Set C(X, ℂ)) := I.isClosed'
    rw [_root_.ContinuousMap.idealOfSet_ofIdeal_isClosed hclosed, Ideal.toTwoSided_asIdeal]
  map_rel_iff' {A B} := by
    change closedIdealOfClosed (OrderDual.ofDual A) ≤ closedIdealOfClosed (OrderDual.ofDual B) ↔
      OrderDual.ofDual B ≤ OrderDual.ofDual A
    refine ⟨fun h ↦ ?_, fun h f hf ↦ mem_closedIdealOfClosed.mpr fun x hx ↦
      mem_closedIdealOfClosed.mp hf x (h hx)⟩
    have h' : _root_.ContinuousMap.idealOfSet ℂ ((OrderDual.ofDual A : Closeds X) : Set X)ᶜ ≤
        _root_.ContinuousMap.idealOfSet ℂ ((OrderDual.ofDual B : Closeds X) : Set X)ᶜ := by
      intro f hf
      rw [← Ideal.mem_toTwoSided] at hf ⊢
      exact h hf
    have hset := (_root_.ContinuousMap.ideal_gc X ℂ).monotone_l h'
    rw [_root_.ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ
        (OrderDual.ofDual A).isClosed.isOpen_compl,
      _root_.ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ
        (OrderDual.ofDual B).isClosed.isOpen_compl]
      at hset
    exact Set.compl_subset_compl.mp hset

@[simp, grind =]
theorem closedsOrderIsoClosedTwoSidedIdeal_apply (A : (Closeds X)ᵒᵈ) :
    closedsOrderIsoClosedTwoSidedIdeal X A = closedIdealOfClosed (OrderDual.ofDual A) := by rfl

variable {X} in
/-- Membership characterization for the inverse of `closedsOrderIsoClosedTwoSidedIdeal`. -/
theorem mem_ofDual_closedsOrderIsoClosedTwoSidedIdeal_symm {I : ClosedTwoSidedIdeal C(X, ℂ)}
    {x : X} :
    x ∈ OrderDual.ofDual ((closedsOrderIsoClosedTwoSidedIdeal X).symm I) ↔
      ∀ f ∈ I, f x = 0 := by
  change x ∈ (_root_.ContinuousMap.setOfIdeal I.toTwoSidedIdeal.asIdeal)ᶜ ↔ ∀ f ∈ I, f x = 0
  rw [Set.mem_compl_iff, _root_.ContinuousMap.notMem_setOfIdeal]
  exact ⟨fun h f hf ↦ h hf, fun h f hf ↦ h f hf⟩

/-- Identification of the Fell topology on `ClosedTwoSidedIdeal C(X, ℂ)` with `ChabautyCloseds X`
via `primIdealSpaceHomeomorph X`. -/
noncomputable def closedTwoSidedIdealHomeomorphChabauty :
    ClosedTwoSidedIdeal C(X, ℂ) ≃ₜ ChabautyCloseds X :=
  let e := primIdealSpaceHomeomorph X
  ClosedTwoSidedIdeal.fellHomeomorph.trans
    { toFun := fun F ↦ ⟨F.toCloseds.preimage e.continuous⟩
      invFun := fun G ↦ ⟨G.toCloseds.preimage e.symm.continuous⟩
      left_inv := fun F ↦ ChabautyCloseds.ext <| Closeds.ext <| Set.ext fun P ↦ by
        simp [Closeds.preimage]
      right_inv := fun G ↦ ChabautyCloseds.ext <| Closeds.ext <| Set.ext fun x ↦ by
        simp [Closeds.preimage]
      continuous_toFun := by exact continuous_chabautyCloseds_preimage e
      continuous_invFun := by exact continuous_chabautyCloseds_preimage e.symm }

variable {X} in
@[simp, grind =]
theorem mem_closedTwoSidedIdealHomeomorphChabauty {I : ClosedTwoSidedIdeal C(X, ℂ)} {x : X} :
    x ∈ closedTwoSidedIdealHomeomorphChabauty X I ↔ ∀ f ∈ I, f x = 0 := by
  change primIdealSpaceHomeomorph X x ∈ I.fell ↔ ∀ f ∈ I, f x = 0
  rw [ClosedTwoSidedIdeal.mem_fell]
  exact ⟨fun h f hf ↦ mem_primIdealSpaceHomeomorph_apply.mp (h hf),
    fun h f hf ↦ mem_primIdealSpaceHomeomorph_apply.mpr (h f hf)⟩

@[simp, grind =]
theorem closedTwoSidedIdealHomeomorphChabauty_closedIdealOfClosed (A : Closeds X) :
    closedTwoSidedIdealHomeomorphChabauty X (closedIdealOfClosed A) = ⟨A⟩ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_closedTwoSidedIdealHomeomorphChabauty, mem_closedIdealOfClosed,
    ChabautyCloseds.mem_mk]
  refine ⟨fun h ↦ ?_, fun hx _ hf ↦ hf x hx⟩
  by_contra hxA
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
    A.isClosed (isClosed_singleton (x := x)) (Set.disjoint_singleton_right.mpr hxA)
  let g : C(X, ℂ) := ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hgx := h g fun y hy ↦ by simp [g, hφ0 hy]
  simp [g, hφ1 (Set.mem_singleton x)] at hgx

@[simp, grind =]
theorem closedTwoSidedIdealHomeomorphChabauty_symm_mk (A : Closeds X) :
    (closedTwoSidedIdealHomeomorphChabauty X).symm ⟨A⟩ = closedIdealOfClosed A :=
  (closedTwoSidedIdealHomeomorphChabauty X).symm_apply_eq.mpr
    (closedTwoSidedIdealHomeomorphChabauty_closedIdealOfClosed X A).symm

@[simp]
theorem closedTwoSidedIdealHomeomorphChabauty_bot :
    closedTwoSidedIdealHomeomorphChabauty X (⊥ : ClosedTwoSidedIdeal C(X, ℂ)) = ⊤ :=
  SetLike.ext fun x ↦ by simp

@[simp]
theorem closedTwoSidedIdealHomeomorphChabauty_top :
    closedTwoSidedIdealHomeomorphChabauty X (⊤ : ClosedTwoSidedIdeal C(X, ℂ)) = ⊥ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_closedTwoSidedIdealHomeomorphChabauty, ClosedTwoSidedIdeal.mem_top, forall_const,
    ChabautyCloseds.notMem_bot, iff_false, not_forall]
  exact ⟨1, one_ne_zero⟩

end CompactT2

end ContinuousMap

/-! ### Section 4: Concrete Witnesses on `ℂ`, `M₂(ℂ)`, and `C(Bool, ℂ)` -/

namespace CStarAlgebra

open _root_.CStarAlgebra

/-- Every closed two-sided ideal of `ℂ` is either `⊥` or `⊤`. -/
theorem closedTwoSidedIdeal_complex_eq_bot_or_top (I : ClosedTwoSidedIdeal ℂ) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (ClosedTwoSidedIdeal.ext <| TwoSidedIdeal.ext fun w ↦
        ⟨fun hw ↦ h w hw, fun hw ↦
          (ClosedTwoSidedIdeal.mem_bot.mp hw).symm ▸ I.toTwoSidedIdeal.zero_mem⟩)
    have h1 : (1 : ℂ) ∈ I := by
      simpa [inv_mul_cancel₀ hz0] using I.mul_mem_left z⁻¹ hz
    exact ClosedTwoSidedIdeal.ext <| TwoSidedIdeal.ext fun w ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left w h1⟩

/-- Non-vacuity witness on `ℂ`: `ClosedTwoSidedIdeal ℂ` has distinct `⊥` and `⊤`. -/
theorem nontrivial_closedTwoSidedIdeal_complex : (⊥ : ClosedTwoSidedIdeal ℂ) ≠ ⊤ := bot_ne_top

/-- `PrimIdealSpace ℂ` consists of a unique primitive ideal, equal to `⊥`. -/
theorem existsUnique_primIdeal_complex : ∃! P : PrimIdealSpace ℂ, P.ideal = ⊥ := by
  obtain ⟨P, -, _⟩ := ClosedTwoSidedIdeal.exists_primIdeal_le_notMem
    (I := (⊥ : ClosedTwoSidedIdeal ℂ))
    (one_ne_zero : (1 : ℂ) ∉ (⊥ : ClosedTwoSidedIdeal ℂ))
  have hbot (R : PrimIdealSpace ℂ) : R.ideal = ⊥ := by
    rcases closedTwoSidedIdeal_complex_eq_bot_or_top ⟨R.ideal, R.isPrimitive.isClosed⟩ with h | h
    · exact congrArg ClosedTwoSidedIdeal.toTwoSidedIdeal h
    · exfalso; exact R.isPrimitive.ne_top (congrArg ClosedTwoSidedIdeal.toTwoSidedIdeal h)
  exact ⟨P, hbot P, fun Q _ ↦ PrimIdealSpace.ext ((hbot Q).trans (hbot P).symm)⟩

/-- Every closed two-sided ideal of the noncommutative simple $C^*$-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ` is either `⊥` or `⊤`. -/
theorem closedTwoSidedIdeal_cstarMatrix_two_eq_bot_or_top
    (I : ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨M, hMI, hM0⟩ : ∃ M ∈ I, M ≠ 0 := by
      by_contra h; push Not at h
      exact hbot (ClosedTwoSidedIdeal.ext <| TwoSidedIdeal.ext fun N ↦
        ⟨fun hN ↦ h N hN, fun hN ↦
          (ClosedTwoSidedIdeal.mem_bot.mp hN).symm ▸ I.toTwoSidedIdeal.zero_mem⟩)
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, M a b ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (CStarMatrix.ext fun a b ↦ h a b)
    let E (i j : Fin 2) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))
    have hunit (i : Fin 2) : E i i ∈ I := by
      have hprod : ((M a b)⁻¹ • E i a) * M * E b i = E i i := by
        apply CStarMatrix.ofMatrix.symm.injective; ext r s
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul]
        change (((M a b)⁻¹ • Matrix.single i a (1 : ℂ)) * CStarMatrix.ofMatrix.symm M *
          Matrix.single b i (1 : ℂ)) r s = Matrix.single i i (1 : ℂ) r s
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
        rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp),
          Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]
        by_cases hir : i = r <;> by_cases his : i = s <;> simp [hir, his, inv_mul_cancel₀ hab]
      rw [← hprod]
      exact I.mul_mem_right (E b i) (I.mul_mem_left ((M a b)⁻¹ • E i a) hMI)
    have h1 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∈ I := by
      have hsum : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = E 0 0 + E 1 1 := by
        ext r s
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) r s =
          Matrix.single 0 0 (1 : ℂ) r s + Matrix.single 1 1 (1 : ℂ) r s
        fin_cases r <;> fin_cases s <;> simp [Matrix.single]
      rw [hsum]
      exact add_mem (hunit 0) (hunit 1)
    exact ClosedTwoSidedIdeal.ext <| TwoSidedIdeal.ext fun N ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left N h1⟩

/-- Non-vacuity and Fell-topology witness on $M_2(\mathbb{C})$: `⊥ ≠ ⊤` in
`ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)`, and their Fell hulls are `⊤` and `⊥`. -/
theorem nontrivial_closedTwoSidedIdeal_cstarMatrix_two :
    (⊥ : ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)) ≠ ⊤ ∧
      (⊥ : ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).fell = ⊤ ∧
      (⊤ : ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).fell = ⊥ :=
  ⟨bot_ne_top, ClosedTwoSidedIdeal.fell_bot, ClosedTwoSidedIdeal.fell_top⟩

/-- `PrimIdealSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)` has a unique primitive ideal, equal to `⊥`. -/
theorem existsUnique_primIdeal_cstarMatrix_two :
    ∃! P : PrimIdealSpace (CStarMatrix (Fin 2) (Fin 2) ℂ), P.ideal = ⊥ := by
  have h1 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∉
      (⊥ : ClosedTwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    rw [ClosedTwoSidedIdeal.mem_bot]; exact one_ne_zero
  obtain ⟨P, -, -⟩ := ClosedTwoSidedIdeal.exists_primIdeal_le_notMem h1
  have hbot (R : PrimIdealSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) : R.ideal = ⊥ := by
    rcases closedTwoSidedIdeal_cstarMatrix_two_eq_bot_or_top
        ⟨R.ideal, R.isPrimitive.isClosed⟩ with h | h
    · exact congrArg ClosedTwoSidedIdeal.toTwoSidedIdeal h
    · exfalso; exact R.isPrimitive.ne_top (congrArg ClosedTwoSidedIdeal.toTwoSidedIdeal h)
  exact ⟨P, hbot P, fun Q _ ↦ PrimIdealSpace.ext ((hbot Q).trans (hbot P).symm)⟩

end CStarAlgebra

namespace ContinuousMap

open _root_.PaperLib.CStarAlgebra TopologicalSpace

/-- Complete classification of the 4 closed two-sided ideals of $C(\mathrm{Bool}, \mathbb{C})$,
corresponding bijectively to `⊥, {false}, {true}, ⊤` in `Closeds Bool`. -/
theorem closedTwoSidedIdeal_bool_classification :
    let xs : List (ClosedTwoSidedIdeal C(Bool, ℂ)) :=
      [closedIdealOfClosed ⊥, closedIdealOfClosed {false},
        closedIdealOfClosed {true}, closedIdealOfClosed ⊤]
    xs.Nodup ∧ (∀ I : ClosedTwoSidedIdeal C(Bool, ℂ), I ∈ xs) ∧
      closedIdealOfClosed (⊥ : Closeds Bool) = ⊤ ∧
      closedIdealOfClosed (⊤ : Closeds Bool) = ⊥ ∧
      (∀ f : C(Bool, ℂ), f ∈ closedIdealOfClosed ({false} : Closeds Bool) ↔ f false = 0) ∧
      (∀ f : C(Bool, ℂ), f ∈ closedIdealOfClosed ({true} : Closeds Bool) ↔ f true = 0) := by
  intro xs
  have hnodup_sets :
      [(⊥ : Closeds Bool), ({false} : Closeds Bool),
        ({true} : Closeds Bool), (⊤ : Closeds Bool)].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, by simp⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · have hmem : (false : Bool) ∈ ({false} : Closeds Bool) := rfl
        rw [← h] at hmem; exact Set.notMem_empty false hmem
      · have hmem : (true : Bool) ∈ ({true} : Closeds Bool) := rfl
        rw [← h] at hmem; exact Set.notMem_empty true hmem
      · have hmem : (false : Bool) ∈ (⊤ : Closeds Bool) := trivial
        rw [← h] at hmem; exact Set.notMem_empty false hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · have : (true : Bool) ∈ ({false} : Closeds Bool) := h ▸ (Closeds.mem_singleton.mpr rfl)
        simp at this
      · have : (true : Bool) ∈ ({false} : Closeds Bool) := h ▸ trivial
        simp at this
    · simp only [List.mem_singleton]
      intro h
      have : (false : Bool) ∈ ({true} : Closeds Bool) := h ▸ trivial
      simp at this
  have hinj : Function.Injective (closedIdealOfClosed (X := Bool)) := fun A B h ↦
    OrderDual.toDual.injective <| (closedsOrderIsoClosedTwoSidedIdeal Bool).injective h
  refine ⟨?_, fun I ↦ ?_, closedIdealOfClosed_bot, closedIdealOfClosed_top,
    fun f ↦ by simp, fun f ↦ by simp⟩
  · have hxs_eq : xs = [⊥, {false}, {true}, ⊤].map (closedIdealOfClosed (X := Bool)) := rfl
    rw [hxs_eq]
    exact hnodup_sets.map hinj
  · obtain ⟨A, hA⟩ := (closedsOrderIsoClosedTwoSidedIdeal Bool).surjective I
    let B : Closeds Bool := OrderDual.ofDual A
    have hBI : closedIdealOfClosed B = I := hA
    rw [← hBI]
    by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
    · have hB : B = ⊤ := Closeds.ext <| Set.ext fun b ↦ by cases b <;> simp [hf, ht]
      rw [hB]; simp [xs]
    · have hB : B = {false} := Closeds.ext <| Set.ext fun b ↦ by cases b <;> simp [hf, ht]
      rw [hB]; simp [xs]
    · have hB : B = {true} := Closeds.ext <| Set.ext fun b ↦ by cases b <;> simp [hf, ht]
      rw [hB]; simp [xs]
    · have hB : B = ⊥ := Closeds.ext <| Set.ext fun b ↦ by cases b <;> simp [hf, ht]
      rw [hB]; simp [xs]

end ContinuousMap

end PaperLib
