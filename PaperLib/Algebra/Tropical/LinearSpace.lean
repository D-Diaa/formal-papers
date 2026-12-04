module

public import PaperLib.Algebra.Tropical.Prevaluation.BendingLocus
public import PaperLib.Algebra.Tropical.Prevaluation.Defs
public import PaperLib.Algebra.Tropical.Prevaluation.WeightValuation

import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Tropical Linear Spaces, Matroid-Compatible Bases, and Circuit Tropical Bases

This module develops tropical linear spaces (Bergman fans), Di Rocco–Jabbusch–Smith
matroid-compatible bases, multi-Rees filtration components, and the circuit tropical basis theorem
for linear presentation ideals:

1. **Linear Presentation Ideals, Circuits, Bergman Fans, and Matroid Compatibility**:
   For a family `b : ι → E` in a `k`-module `E`, `Module.linearRelationSubmodule` cuts out the
   kernel of `Finsupp.linearCombination k b`, `Module.linearRelationPoly` maps each relation `c` to
   `∑ i, C (c i) * X i ∈ MvPolynomial ι k`, `Module.linearPresentationIdeal` generates `L_b`,
   `Module.IsLinearCircuit` characterizes minimal-support nonzero relations, `Module.bergmanFan`
   defines the Bergman fan over any preordered `Γ`, `Module.IsCompatiblySpannedOn` and
   `Module.IsCompatibleBasis` formalize Di Rocco–Jabbusch–Smith compatible bases, and
   `Submodule.multiReesComponent` defines multi-Rees intersections `⨅ i, G i (r i)`.
2. **Circuit Elimination, Adapted Sum Containment, and Circuit Tropical Basis of `L_b`**:
   Over a field `K`, `Module.exists_isLinearCircuit_subset_support` proves strong-induction circuit
   elimination (`j ∈ c₀.support ⊆ c.support`), `Module.mem_bergmanFan_iff_forall_isLinearCircuit`
   reduces Bergman fan membership to circuits,
   `Module.exists_mem_of_mem_iSup_of_isCompatiblySpannedOn` establishes adapted sum containment,
   and `Module.isTropicalBasis_linearCircuits` (together with
   `Module.isTropicalBasis_linearCircuits_pi`) proves that circuit linear forms form a tropical
   basis of `L_b` over `MinTropical (WithTop Γ)` and over `α → MinTropical (WithTop Γ)`.

## Main declarations

* `Module.linearRelationSubmodule`, `Module.linearRelationPoly`, `Module.linearPresentationIdeal`,
  `Module.IsLinearCircuit`, `Module.bergmanFan`
* `Module.IsCompatiblySpannedOn`, `Module.IsCompatibleBasis`, `Submodule.multiReesComponent`
* `Module.exists_isLinearCircuit_subset_support`,
  `Module.mem_bergmanFan_iff_forall_isLinearCircuit`,
  `Module.mem_tropBendingLocus_linearRelationPoly_iff`,
  `Module.bergmanFan_coe_iff_mem_iInter_circuits`
* `Module.exists_mem_of_mem_iSup_of_isCompatiblySpannedOn`,
  `Module.exists_mem_of_mem_sum_of_isCompatiblySpannedOn`
* `Module.isTropicalBasis_linearCircuits`, `Module.isTropicalBasis_linearCircuits_pi`
* `Module.exists_linearSpace_circuit_witness_rat`
-/

@[expose] public section

/-! ### Linear Relations, Presentation Ideals, Circuits, and Bergman Fans -/

namespace Module

section CommRing

variable (k : Type*) [CommRing k] {E ι : Type*} [AddCommGroup E] [Module k E]

/-- The *linear relation submodule* `ker (c ↦ ∑ i ∈ c.support, c i • b i) ≤ (ι →₀ k)` of `b`. -/
noncomputable def linearRelationSubmodule (b : ι → E) : Submodule k (ι →₀ k) :=
  LinearMap.ker (Finsupp.linearCombination k b)

/-- Defining formula for `Module.linearRelationSubmodule`. -/
theorem linearRelationSubmodule_def (b : ι → E) :
    linearRelationSubmodule k b = LinearMap.ker (Finsupp.linearCombination k b) := rfl

/-- Membership in `Module.linearRelationSubmodule k b` holds iff the linear combination of `b`
with coefficients `c` vanishes. -/
@[simp, grind =]
theorem mem_linearRelationSubmodule_iff {b : ι → E} {c : ι →₀ k} :
    c ∈ linearRelationSubmodule k b ↔ Finsupp.linearCombination k b c = 0 := Iff.rfl

/-- Sum characterization `c ∈ linearRelationSubmodule k b ↔ ∑ i ∈ c.support, c i • b i = 0`. -/
theorem mem_linearRelationSubmodule_iff_sum {b : ι → E} {c : ι →₀ k} :
    c ∈ linearRelationSubmodule k b ↔ ∑ i ∈ c.support, c i • b i = 0 := by
  rw [mem_linearRelationSubmodule_iff, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The homogeneous *linear form* `ℓ_c = ∑ i ∈ c.support, C (c i) * X i ∈ MvPolynomial ι k`. -/
noncomputable def linearRelationPoly : (ι →₀ k) →ₗ[k] MvPolynomial ι k :=
  Finsupp.linearCombination k (fun i : ι ↦ MvPolynomial.X i)

/-- Defining formula for `Module.linearRelationPoly`. -/
theorem linearRelationPoly_def (c : ι →₀ k) :
    linearRelationPoly k c = c.sum (fun i a ↦ a • (MvPolynomial.X i : MvPolynomial ι k)) := rfl

/-- Evaluating `Module.linearRelationPoly k` on `Finsupp.single i a` yields `C a * X i`. -/
@[simp, grind =]
theorem linearRelationPoly_single (i : ι) (a : k) :
    linearRelationPoly k (Finsupp.single i a) = MvPolynomial.C a * MvPolynomial.X i := by
  rw [linearRelationPoly, Finsupp.linearCombination_single, Algebra.smul_def]
  rfl

/-- Expansion of `linearRelationPoly k c` as `∑ i ∈ c.support, C (c i) * X i`. -/
theorem linearRelationPoly_eq_sum (c : ι →₀ k) :
    linearRelationPoly k c = ∑ i ∈ c.support, MvPolynomial.C (c i) * MvPolynomial.X i := by
  rw [linearRelationPoly, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def]
  rfl

/-- Coefficient formula for `linearRelationPoly k c` at `Finsupp.single i 1`. -/
@[simp]
theorem coeff_linearRelationPoly_single (c : ι →₀ k) (i : ι) :
    (linearRelationPoly k c).coeff (Finsupp.single i 1) = c i := by
  classical
  rw [linearRelationPoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ c.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · exact fun _ _ hji ↦ ite_eq_right hji
    · exact fun hnot ↦ absurd hi hnot
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ hi (h ▸ hj)),
      Finsupp.notMem_support_iff.mp hi]

/-- Support identification `(linearRelationPoly k c).support = c.support.map (single · 1)`. -/
theorem support_linearRelationPoly (c : ι →₀ k) :
    (linearRelationPoly k c).support =
      c.support.map
        ⟨fun i : ι ↦ Finsupp.single i 1, Finsupp.single_left_injective one_ne_zero⟩ := by
  classical
  ext m
  simp only [MvPolynomial.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hm
    rw [linearRelationPoly_eq_sum, MvPolynomial.coeff_sum] at hm
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hne
    by_cases him : Finsupp.single i 1 = m
    · exact ⟨i, hi, him⟩
    · rw [ite_eq_right him, mul_zero] at hne; exact absurd rfl hne
  · rintro ⟨i, hi, rfl⟩
    rw [coeff_linearRelationPoly_single]
    exact Finsupp.mem_support_iff.mp hi

/-- Evaluating `linearRelationPoly k c` along `MvPolynomial.aeval f` computes
`c.sum (fun i a ↦ algebraMap k A a * f i)`. -/
@[simp]
theorem aeval_linearRelationPoly {A : Type*} [CommSemiring A] [Algebra k A] (f : ι → A)
    (c : ι →₀ k) :
    MvPolynomial.aeval f (linearRelationPoly k c) =
      c.sum (fun i a ↦ algebraMap k A a * f i) := by
  rw [linearRelationPoly_eq_sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

/-- The *linear presentation ideal* `L_b ⊆ MvPolynomial ι k` generated by `{ℓ_c | c ∈ rel(b)}`. -/
noncomputable def linearPresentationIdeal (b : ι → E) : Ideal (MvPolynomial ι k) :=
  Ideal.span (linearRelationPoly k '' (linearRelationSubmodule k b : Set (ι →₀ k)))

/-- Defining formula for `Module.linearPresentationIdeal`. -/
theorem linearPresentationIdeal_def (b : ι → E) :
    linearPresentationIdeal k b =
      Ideal.span (linearRelationPoly k '' (linearRelationSubmodule k b : Set (ι →₀ k))) := rfl

/-- Every `c ∈ linearRelationSubmodule k b` gives `ℓ_c ∈ linearPresentationIdeal k b`. -/
theorem linearRelationPoly_mem_linearPresentationIdeal {b : ι → E} {c : ι →₀ k}
    (hc : c ∈ linearRelationSubmodule k b) :
    linearRelationPoly k c ∈ linearPresentationIdeal k b :=
  Ideal.subset_span ⟨c, hc, rfl⟩

/-- When `A` is a commutative `k`-algebra and `φ : Submodule.span k (b '' S) →ₗ[k] A` maps `b i`
(`i ∈ S`) to `f i : A`, every `c ∈ linearRelationSubmodule k b` supported in `S` vanishes under
`MvPolynomial.aeval f`. -/
theorem aeval_linearRelationPoly_eq_zero_of_linearMap {A : Type*} [CommRing A] [Algebra k A]
    {b : ι → E} {S : Set ι} (φ : Submodule.span k (b '' S) →ₗ[k] A) {f : ι → A}
    (hf : ∀ i : ι, (hi : i ∈ S) → f i = φ ⟨b i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)
    {c : ι →₀ k} (hc : c ∈ linearRelationSubmodule k b) (hsupp : (c.support : Set ι) ⊆ S) :
    MvPolynomial.aeval f (linearRelationPoly k c) = 0 := by
  rw [aeval_linearRelationPoly, Finsupp.sum]
  have hsum_sub :
      ∑ x : c.support,
          c x.1 • (⟨b x.1, Submodule.subset_span ⟨x.1, hsupp x.2, rfl⟩⟩ :
            Submodule.span k (b '' S)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ x ∈ c.support.attach, c x.1 • b x.1 = 0
    rw [Finset.sum_attach c.support (fun i ↦ c i • b i)]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  calc
    ∑ i ∈ c.support, algebraMap k A (c i) * f i
      = ∑ x ∈ c.support.attach, algebraMap k A (c x.1) * f x.1 := (Finset.sum_attach _ _).symm
    _ = ∑ x : c.support, c x.1 • φ ⟨b x.1, Submodule.subset_span ⟨x.1, hsupp x.2, rfl⟩⟩ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hf x.1 (hsupp x.2), Algebra.smul_def]
    _ = φ (∑ x : c.support, c x.1 • ⟨b x.1, Submodule.subset_span ⟨x.1, hsupp x.2, rfl⟩⟩) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (φ.map_smul _ _).symm
    _ = 0 := by rw [hsum_sub, φ.map_zero]

/-- In a commutative `k`-algebra `A`, `linearPresentationIdeal k b` lies in
`RingHom.ker (MvPolynomial.aeval b).toRingHom`. -/
theorem linearPresentationIdeal_le_ker_aeval {A : Type*} [CommRing A] [Algebra k A] (b : ι → A) :
    linearPresentationIdeal k b ≤ RingHom.ker (MvPolynomial.aeval (R := k) b).toRingHom := by
  rw [linearPresentationIdeal, Ideal.span_le]
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change MvPolynomial.aeval b (linearRelationPoly k c) = 0
  rw [aeval_linearRelationPoly]
  simpa [Finsupp.linearCombination_apply, Algebra.smul_def] using hc

/-- A nonzero linear relation `c ∈ linearRelationSubmodule k b` is a *linear circuit* of `b` if its
support is minimal among supports of nonzero relations. -/
def IsLinearCircuit (b : ι → E) (c : ι →₀ k) : Prop :=
  c ∈ linearRelationSubmodule k b ∧ c ≠ 0 ∧
    ∀ ⦃d : ι →₀ k⦄, d ∈ linearRelationSubmodule k b → d ≠ 0 → d.support ⊆ c.support →
      d.support = c.support

/-- Defining formula for `Module.IsLinearCircuit`. -/
theorem isLinearCircuit_def (b : ι → E) (c : ι →₀ k) :
    IsLinearCircuit k b c =
      (c ∈ linearRelationSubmodule k b ∧ c ≠ 0 ∧
        ∀ ⦃d : ι →₀ k⦄, d ∈ linearRelationSubmodule k b → d ≠ 0 → d.support ⊆ c.support →
          d.support = c.support) := rfl

/-- Equivalence unfolding `Module.IsLinearCircuit`. -/
@[grind =]
theorem isLinearCircuit_iff {b : ι → E} {c : ι →₀ k} :
    IsLinearCircuit k b c ↔
      c ∈ linearRelationSubmodule k b ∧ c ≠ 0 ∧
        ∀ ⦃d : ι →₀ k⦄, d ∈ linearRelationSubmodule k b → d ≠ 0 → d.support ⊆ c.support →
          d.support = c.support := Iff.rfl

/-- For `[Preorder Γ]`, the *Bergman fan* (or *tropical linear space*) of `b : ι → E` is the set of
`w : ι → Γ` such that for every linear relation `c` of `b` and `j ∈ c.support` there exists
`i ∈ c.support \ {j}` with `w i ≤ w j`. -/
def bergmanFan {Γ : Type*} [Preorder Γ] (b : ι → E) : Set (ι → Γ) :=
  {w : ι → Γ | ∀ c ∈ linearRelationSubmodule k b, ∀ j ∈ c.support,
    ∃ i ∈ c.support, i ≠ j ∧ w i ≤ w j}

/-- Defining formula for `Module.bergmanFan`. -/
theorem bergmanFan_def {Γ : Type*} [Preorder Γ] (b : ι → E) :
    bergmanFan k (Γ := Γ) b =
      {w : ι → Γ | ∀ c ∈ linearRelationSubmodule k b, ∀ j ∈ c.support,
        ∃ i ∈ c.support, i ≠ j ∧ w i ≤ w j} := rfl

/-- Membership characterization for `Module.bergmanFan`. -/
@[simp, grind =]
theorem mem_bergmanFan_iff {Γ : Type*} [Preorder Γ] {b : ι → E} {w : ι → Γ} :
    w ∈ bergmanFan k b ↔
      ∀ c ∈ linearRelationSubmodule k b, ∀ j ∈ c.support,
        ∃ i ∈ c.support, i ≠ j ∧ w i ≤ w j := Iff.rfl

/-- Equivalent formulation of `bergmanFan` using `c.support.erase j` when `[DecidableEq ι]`. -/
theorem mem_bergmanFan_iff_erase [DecidableEq ι] {Γ : Type*} [Preorder Γ] {b : ι → E}
    {w : ι → Γ} :
    w ∈ bergmanFan k b ↔
      ∀ c ∈ linearRelationSubmodule k b, ∀ j ∈ c.support,
        ∃ i ∈ c.support.erase j, w i ≤ w j := by
  simp only [mem_bergmanFan_iff, Finset.mem_erase]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun ⟨i, hi, hij, hle⟩ ↦ ⟨i, ⟨hij, hi⟩, hle⟩, fun ⟨i, ⟨hij, hi⟩, hle⟩ ↦ ⟨i, hi, hij, hle⟩⟩

/-! ### Di Rocco–Jabbusch–Smith Matroid-Compatible Bases and Multi-Rees Components -/

/-- A `k`-submodule `N ≤ E` is *compatibly spanned* on `s ⊆ ι` along `b : ι → E` if
`Submodule.span k {x | ∃ i ∈ s, b i = x ∧ x ∈ N} = N`. -/
def IsCompatiblySpannedOn (b : ι → E) (N : Submodule k E) (s : Set ι) : Prop :=
  Submodule.span k {x : E | ∃ i ∈ s, b i = x ∧ x ∈ N} = N

/-- Defining formula for `Module.IsCompatiblySpannedOn`. -/
theorem isCompatiblySpannedOn_def (b : ι → E) (N : Submodule k E) (s : Set ι) :
    IsCompatiblySpannedOn k b N s =
      (Submodule.span k {x : E | ∃ i ∈ s, b i = x ∧ x ∈ N} = N) := rfl

/-- Equivalence unfolding `Module.IsCompatiblySpannedOn`. -/
@[simp, grind =]
theorem isCompatiblySpannedOn_iff {b : ι → E} {N : Submodule k E} {s : Set ι} :
    IsCompatiblySpannedOn k b N s ↔
      Submodule.span k {x : E | ∃ i ∈ s, b i = x ∧ x ∈ N} = N := Iff.rfl

/-- `IsCompatiblySpannedOn` is equivalent to `N ≤ Submodule.span k (b '' {i ∈ s | b i ∈ N})`. -/
theorem isCompatiblySpannedOn_iff_le {b : ι → E} {N : Submodule k E} {s : Set ι} :
    IsCompatiblySpannedOn k b N s ↔
      N ≤ Submodule.span k (b '' {i : ι | i ∈ s ∧ b i ∈ N}) := by
  have hset : {x : E | ∃ i ∈ s, b i = x ∧ x ∈ N} = b '' {i : ι | i ∈ s ∧ b i ∈ N} := by
    ext x
    constructor
    · rintro ⟨i, his, hbi, hN⟩
      exact ⟨i, ⟨his, hbi.symm ▸ hN⟩, hbi⟩
    · rintro ⟨i, ⟨his, hN⟩, hbi⟩
      exact ⟨i, his, hbi, hbi ▸ hN⟩
  rw [isCompatiblySpannedOn_iff, hset]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm
    (Submodule.span_le.mpr fun _ ⟨_, ⟨_, hN⟩, hbi⟩ ↦ hbi ▸ hN) h⟩

/-- A subset `s ⊆ ι` is a *Di Rocco–Jabbusch–Smith matroid-compatible basis* for a submodule
family `F : α → Submodule k E` along `b : ι → E` if `b` is `k`-linearly independent on `s`, spans
`E`, and compatibly spans each `F a`. -/
def IsCompatibleBasis {α : Type*} (b : ι → E) (F : α → Submodule k E) (s : Set ι) : Prop :=
  LinearIndepOn k b s ∧ Submodule.span k (b '' s) = ⊤ ∧
    ∀ a : α, IsCompatiblySpannedOn k b (F a) s

/-- Defining formula for `Module.IsCompatibleBasis`. -/
theorem isCompatibleBasis_def {α : Type*} (b : ι → E) (F : α → Submodule k E) (s : Set ι) :
    IsCompatibleBasis k b F s =
      (LinearIndepOn k b s ∧ Submodule.span k (b '' s) = ⊤ ∧
        ∀ a : α, IsCompatiblySpannedOn k b (F a) s) := rfl

/-- Equivalence unfolding `Module.IsCompatibleBasis`. -/
@[grind =]
theorem isCompatibleBasis_iff {α : Type*} {b : ι → E} {F : α → Submodule k E} {s : Set ι} :
    IsCompatibleBasis k b F s ↔
      LinearIndepOn k b s ∧ Submodule.span k (b '' s) = ⊤ ∧
        ∀ a : α, Submodule.span k {x : E | ∃ i ∈ s, b i = x ∧ x ∈ F a} = F a := Iff.rfl

end CommRing

end Module

namespace Submodule

/-- Given a family of `ℤ`-indexed submodule filtrations `G : ι → ℤ → Submodule k A`, its
*multi-Rees component* at `r : ι → ℤ` is `⨅ i : ι, G i (r i)`. -/
def multiReesComponent {k A ι : Type*} [Semiring k] [AddCommMonoid A] [Module k A]
    (G : ι → ℤ → Submodule k A) (r : ι → ℤ) : Submodule k A :=
  ⨅ i : ι, G i (r i)

/-- Defining formula for `Submodule.multiReesComponent`. -/
theorem multiReesComponent_def {k A ι : Type*} [Semiring k] [AddCommMonoid A] [Module k A]
    (G : ι → ℤ → Submodule k A) (r : ι → ℤ) :
    multiReesComponent G r = ⨅ i : ι, G i (r i) := rfl

/-- Membership in `Submodule.multiReesComponent G r` holds iff `x ∈ G i (r i)` for all `i`. -/
@[simp, grind =]
theorem mem_multiReesComponent_iff {k A ι : Type*} [Semiring k] [AddCommMonoid A] [Module k A]
    {G : ι → ℤ → Submodule k A} {r : ι → ℤ} {x : A} :
    x ∈ multiReesComponent G r ↔ ∀ i : ι, x ∈ G i (r i) :=
  Submodule.mem_iInf _

/-- Antitonicity of `multiReesComponent G` when each filtration `G i` is descending (`Antitone`). -/
theorem multiReesComponent_antitone {k A ι : Type*} [Semiring k] [AddCommMonoid A] [Module k A]
    {G : ι → ℤ → Submodule k A} (hG : ∀ i : ι, Antitone (G i)) :
    Antitone (multiReesComponent G) :=
  fun _ _ hr _ hx ↦ mem_multiReesComponent_iff.mpr fun i ↦
    hG i (hr i) (mem_multiReesComponent_iff.mp hx i)

end Submodule

/-! ### Circuit Elimination, Adapted Sum Containment, and Circuit Tropical Basis Theorem -/

namespace Module

section Field

variable (K : Type*) [Field K] {E ι : Type*} [AddCommGroup E] [Module K E]

/-- **Circuit elimination**: for every `c ∈ linearRelationSubmodule K b` and `j ∈ c.support`, there
exists a linear circuit `c₀` of `b` with `j ∈ c₀.support` and `c₀.support ⊆ c.support`. -/
theorem exists_isLinearCircuit_subset_support {b : ι → E} {c : ι →₀ K}
    (hc : c ∈ linearRelationSubmodule K b) {j : ι} (hj : j ∈ c.support) :
    ∃ c₀ : ι →₀ K, IsLinearCircuit K b c₀ ∧ j ∈ c₀.support ∧ c₀.support ⊆ c.support := by
  classical
  suffices hstrong : ∀ n : ℕ, ∀ c : ι →₀ K, c.support.card ≤ n →
      c ∈ linearRelationSubmodule K b → j ∈ c.support →
        ∃ c₀ : ι →₀ K, IsLinearCircuit K b c₀ ∧ j ∈ c₀.support ∧ c₀.support ⊆ c.support by
    exact hstrong c.support.card c le_rfl hc hj
  intro n
  induction n with
  | zero =>
    intro c hcard _ hjc
    exact absurd (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard) ▸ hjc) (Finset.notMem_empty j)
  | succ n ih =>
    intro c hcard hc_rel hjc
    have hc_ne : c ≠ 0 := Finsupp.support_nonempty_iff.mp ⟨j, hjc⟩
    by_cases hcirc : IsLinearCircuit K b c
    · exact ⟨c, hcirc, hjc, Finset.Subset.refl _⟩
    · rw [isLinearCircuit_iff] at hcirc
      push Not at hcirc
      obtain ⟨d, hd_rel, hd_ne, hd_sub, hd_neq⟩ := hcirc hc_rel hc_ne
      have hd_ssub : d.support ⊂ c.support := lt_of_le_of_ne hd_sub hd_neq
      have hd_card : d.support.card ≤ n :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hd_ssub).trans_le hcard)
      by_cases hjd : j ∈ d.support
      · obtain ⟨c₀, hc₀, hjc₀, hsub₀⟩ := ih d hd_card hd_rel hjd
        exact ⟨c₀, hc₀, hjc₀, hsub₀.trans hd_sub⟩
      · obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
        have hdk₀ : d k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
        let c' : ι →₀ K := c - (c k₀ / d k₀) • d
        have hc'_rel : c' ∈ linearRelationSubmodule K b :=
          Submodule.sub_mem _ hc_rel (Submodule.smul_mem _ _ hd_rel)
        have hjc' : j ∈ c'.support := by
          rw [Finsupp.mem_support_iff]
          change c j - (c k₀ / d k₀) * d j ≠ 0
          rw [Finsupp.notMem_support_iff.mp hjd, mul_zero, sub_zero]
          exact Finsupp.mem_support_iff.mp hjc
        have hk₀_not : k₀ ∉ c'.support := by
          rw [Finsupp.mem_support_iff, not_not]
          change c k₀ - (c k₀ / d k₀) * d k₀ = 0
          rw [div_mul_cancel₀ _ hdk₀, sub_self]
        have hc'_sub : c'.support ⊆ c.support.erase k₀ := fun i hi ↦ by
          rw [Finset.mem_erase]
          refine ⟨fun hik ↦ hk₀_not (hik ▸ hi), ?_⟩
          rcases Finset.mem_union.mp (Finsupp.support_sub hi) with hic | hid
          · exact hic
          · exact hd_sub (Finsupp.support_smul hid)
        have hc'_card : c'.support.card ≤ n :=
          Nat.le_of_lt_succ ((Finset.card_le_card hc'_sub).trans_lt
            ((Finset.card_erase_lt_of_mem (hd_sub hk₀)).trans_le hcard))
        obtain ⟨c₀, hc₀, hjc₀, hsub₀⟩ := ih c' hc'_card hc'_rel hjc'
        exact ⟨c₀, hc₀, hjc₀, hsub₀.trans (hc'_sub.trans (Finset.erase_subset k₀ c.support))⟩

/-- **Circuit characterization of the Bergman fan**: over a field `K`, membership in
`bergmanFan K b` is determined by linear circuits alone. -/
theorem mem_bergmanFan_iff_forall_isLinearCircuit {Γ : Type*} [Preorder Γ] {b : ι → E}
    {w : ι → Γ} :
    w ∈ bergmanFan K b ↔
      ∀ c : ι →₀ K, IsLinearCircuit K b c → ∀ j ∈ c.support,
        ∃ i ∈ c.support, i ≠ j ∧ w i ≤ w j := by
  refine ⟨fun hw c hc ↦ hw c hc.1, fun hcirc c hc j hj ↦ ?_⟩
  obtain ⟨c₀, hc₀, hj₀, hsub⟩ := exists_isLinearCircuit_subset_support K hc hj
  obtain ⟨i, hi₀, hij, hle⟩ := hcirc c₀ hc₀ j hj₀
  exact ⟨i, hsub hi₀, hij, hle⟩

/-- Two linear circuits with equal support are nonzero scalar multiples of one another. -/
theorem IsLinearCircuit.exists_smul_eq_of_support_eq {b : ι → E} {c₁ c₂ : ι →₀ K}
    (hc₁ : IsLinearCircuit K b c₁) (hc₂ : IsLinearCircuit K b c₂)
    (hsupp : c₁.support = c₂.support) :
    ∃ a : K, a ≠ 0 ∧ c₁ = a • c₂ := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc₁.2.1
  have hc₁i₀ : c₁ i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hc₂i₀ : c₂ i₀ ≠ 0 := Finsupp.mem_support_iff.mp (hsupp ▸ hi₀)
  refine ⟨c₁ i₀ / c₂ i₀, div_ne_zero hc₁i₀ hc₂i₀, ?_⟩
  by_contra hne
  let d : ι →₀ K := c₁ - (c₁ i₀ / c₂ i₀) • c₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_rel : d ∈ linearRelationSubmodule K b :=
    Submodule.sub_mem _ hc₁.1 (Submodule.smul_mem _ _ hc₂.1)
  have hd_sub : d.support ⊆ c₁.support := fun i hi ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_sub hi) with h₁ | h₂
    · exact h₁
    · exact hsupp.symm ▸ Finsupp.support_smul h₂
  have hi₀_not : i₀ ∉ d.support := by
    rw [Finsupp.mem_support_iff, not_not]
    change c₁ i₀ - (c₁ i₀ / c₂ i₀) * c₂ i₀ = 0
    rw [div_mul_cancel₀ _ hc₂i₀, sub_self]
  exact hi₀_not (hc₁.2.2 hd_rel hd_ne hd_sub ▸ hi₀)

/-- **Adapted sum containment (`iSup` form)**: if `b` is linearly independent on `s ⊆ ι`, every
`F m` (`m ∈ S`) is compatibly spanned on `s`, and `j ∈ s` satisfies `b j ∈ ⨆ m ∈ S, F m`, then
`b j ∈ F m` for some `m ∈ S`. -/
theorem exists_mem_of_mem_iSup_of_isCompatiblySpannedOn {α : Type*} {b : ι → E} {s : Set ι}
    (hli : LinearIndepOn K b s) {F : α → Submodule K E} {S : Set α}
    (hspan : ∀ m ∈ S, IsCompatiblySpannedOn K b (F m) s) {j : ι} (hj : j ∈ s)
    (hmem : b j ∈ ⨆ m ∈ S, F m) :
    ∃ m ∈ S, b j ∈ F m := by
  let U : Set ι := {i : ι | i ∈ s ∧ ∃ m ∈ S, b i ∈ F m}
  have hle : (⨆ m ∈ S, F m) ≤ Submodule.span K (b '' U) := by
    refine iSup₂_le fun m hm ↦ (isCompatiblySpannedOn_iff_le K).mp (hspan m hm) |>.trans ?_
    exact Submodule.span_mono (Set.image_mono fun i hi ↦ ⟨hi.1, m, hm, hi.2⟩)
  have hbj : b j ∈ Submodule.span K (b '' U) := hle hmem
  by_contra hnot
  have hjU : j ∉ U := fun h ↦ hnot h.2
  let f : U → s := fun u ↦ ⟨u.1, u.2.1⟩
  have hdisj := hli.disjoint_span_image
    (s := ({⟨j, hj⟩} : Set s)) (t := Set.range f) (by
      rw [Set.disjoint_singleton_left]
      rintro ⟨u, hu⟩
      have hueq : u.1 = j := congrArg Subtype.val hu
      exact hjU (hueq ▸ u.2))
  have himg1 : ((fun x : s ↦ b x.1) '' ({⟨j, hj⟩} : Set s)) = {b j} := Set.image_singleton
  have himg2 : ((fun x : s ↦ b x.1) '' Set.range f) = b '' U := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Subtype.exists, U]
    constructor
    · rintro ⟨i, his, ⟨i', ⟨_, hm⟩, hi'eq⟩, hbi⟩
      have heq : i' = i := congrArg Subtype.val hi'eq
      exact ⟨i, ⟨his, heq ▸ hm⟩, hbi⟩
    · rintro ⟨i, ⟨his, hm⟩, hbi⟩
      exact ⟨i, his, ⟨i, ⟨his, hm⟩, rfl⟩, hbi⟩
  rw [himg1, himg2] at hdisj
  exact hli.ne_zero hj
    (Submodule.disjoint_def.mp hdisj (b j) (Submodule.mem_span_singleton_self (b j)) hbj)

/-- **Adapted finite-sum containment (`Finset.sum` form)**: if `b` is linearly independent on
`s ⊆ ι`, each `F m` (`m ∈ S`) is compatibly spanned on `s`, and `j ∈ s` satisfies
`b j ∈ ∑ m ∈ S, F m`, then `b j ∈ F m` for some `m ∈ S`. -/
theorem exists_mem_of_mem_sum_of_isCompatiblySpannedOn {α : Type*} {b : ι → E} {s : Set ι}
    (hli : LinearIndepOn K b s) {F : α → Submodule K E} {S : Finset α}
    (hspan : ∀ m ∈ S, IsCompatiblySpannedOn K b (F m) s) {j : ι} (hj : j ∈ s)
    (hmem : b j ∈ ∑ m ∈ S, F m) :
    ∃ m ∈ S, b j ∈ F m := by
  have hiSup : b j ∈ ⨆ m ∈ (S : Set α), F m := by
    have hle : ∀ T : Finset α, (∑ m ∈ T, F m) ≤ ⨆ m ∈ (T : Set α), F m := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        exact sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a T) le_rfl)
          (ih.trans (iSup₂_mono' fun m hm ↦ ⟨m, Finset.mem_insert_of_mem hm, le_rfl⟩))
    exact hle S hmem
  exact exists_mem_of_mem_iSup_of_isCompatiblySpannedOn K hli hspan hj hiSup

end Field

/-! ### Circuit Tropical Basis of `linearPresentationIdeal` -/

section CircuitTropicalBasis

variable (K : Type*) [Field K] {E ι Γ : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Bending of `linearRelationPoly K c` at `ψ : ι → O` over a linearly ordered idempotent semiring
`O` holds iff every `j ∈ c.support` satisfies `ψ j = 0` or `∃ i ∈ c.support \ {j}, ψ i ≤ ψ j`. -/
theorem mem_tropBendingLocus_linearRelationPoly_iff {O : Type*} [IdempotentSemiring O]
    [Std.IsLinearOrder O] {c : ι →₀ K} {ψ : ι → O} :
    ψ ∈ MvPolynomial.tropBendingLocus O (linearRelationPoly K c) ↔
      ∀ j ∈ c.support, ψ j = 0 ∨ ∃ i ∈ c.support, i ≠ j ∧ ψ i ≤ ψ j := by
  rw [MvPolynomial.mem_tropBendingLocus_iff_zero_or_exists_ne_le, support_linearRelationPoly]
  constructor
  · intro h j hj
    have hmem : Finsupp.single j 1 ∈
        c.support.map ⟨fun i ↦ Finsupp.single i 1, Finsupp.single_left_injective one_ne_zero⟩ :=
      Finset.mem_map.mpr ⟨j, hj, rfl⟩
    rcases h _ hmem with h0 | ⟨m, hm, hne, hle⟩
    · rw [MvPolynomial.tropMonomialEval_single, pow_one] at h0; exact Or.inl h0
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      change MvPolynomial.tropMonomialEval ψ (Finsupp.single i 1) ≤
        MvPolynomial.tropMonomialEval ψ (Finsupp.single j 1) at hle
      rw [MvPolynomial.tropMonomialEval_single, pow_one,
        MvPolynomial.tropMonomialEval_single, pow_one] at hle
      exact Or.inr ⟨i, hi, fun hij ↦ hne (hij ▸ rfl), hle⟩
  · intro h m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    change MvPolynomial.tropMonomialEval ψ (Finsupp.single j 1) = 0 ∨ _
    rw [MvPolynomial.tropMonomialEval_single, pow_one]
    rcases h j hj with h0 | ⟨i, hi, hij, hle⟩
    · exact Or.inl h0
    · refine Or.inr ⟨Finsupp.single i 1, Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_, ?_⟩
      · exact fun heq ↦ hij (Finsupp.single_left_injective one_ne_zero heq)
      · change MvPolynomial.tropMonomialEval ψ (Finsupp.single i 1) ≤
          MvPolynomial.tropMonomialEval ψ (Finsupp.single j 1)
        rwa [MvPolynomial.tropMonomialEval_single, pow_one,
          MvPolynomial.tropMonomialEval_single, pow_one]

/-- For finite weights `γ : ι → Γ`, `γ ∈ bergmanFan K b` coincides with membership of
`i ↦ trop (γ i)` in the intersection of circuit bending loci. -/
theorem bergmanFan_coe_iff_mem_iInter_circuits {b : ι → E} {γ : ι → Γ} :
    γ ∈ bergmanFan K b ↔
      (fun i ↦ MinTropical.trop (γ i : WithTop Γ)) ∈
        ⋂ (c : ι →₀ K) (_ : IsLinearCircuit K b c),
          MvPolynomial.tropBendingLocus (MinTropical (WithTop Γ)) (linearRelationPoly K c) := by
  rw [mem_bergmanFan_iff_forall_isLinearCircuit, Set.mem_iInter₂]
  refine forall₂_congr fun c _ ↦ ?_
  rw [mem_tropBendingLocus_linearRelationPoly_iff]
  refine forall₂_congr fun j _ ↦ ?_
  exact ⟨fun ⟨i, hi, hij, hle⟩ ↦ Or.inr ⟨i, hi, hij, WithTop.coe_le_coe.mpr hle⟩,
    fun h ↦ h.elim (fun h0 ↦ absurd h0 (MinTropical.trop_coe_ne_zero (γ j)))
      fun ⟨i, hi, hij, hle⟩ ↦ ⟨i, hi, hij, WithTop.coe_le_coe.mp hle⟩⟩

/-- Greedy nonincreasing-`ψ` basis construction on any finite subset `S : Finset ι`. -/
private theorem exists_greedy_basis_subset [DecidableEq ι] {b : ι → E}
    {ψ : ι → MinTropical (WithTop Γ)}
    (hcirc : ∀ c : ι →₀ K, IsLinearCircuit K b c →
      ψ ∈ MvPolynomial.tropBendingLocus (MinTropical (WithTop Γ)) (linearRelationPoly K c))
    (S : Finset ι) :
    ∃ B : Finset ι, B ⊆ S ∧ LinearIndepOn K b (B : Set ι) ∧
      (∀ j ∈ S, b j ∈ Submodule.span K (b '' (B : Set ι))) ∧
      (∀ j ∈ S, ∀ c : ι →₀ K, c ∈ linearRelationSubmodule K b →
        j ∈ c.support → c.support ⊆ insert j B →
          (ψ j = 0 → ∀ i ∈ c.support.erase j, ψ i = 0) ∧
          (ψ j ≠ 0 → ∃ i ∈ c.support.erase j, ψ i = ψ j) ∧
          (∀ i ∈ c.support.erase j, ψ j ≤ ψ i)) := by
  suffices hrec : ∀ (n : ℕ) (U B₀ : Finset ι), U.card = n → Disjoint U B₀ →
      LinearIndepOn K b (B₀ : Set ι) →
      (∀ u ∈ U, ∀ i ∈ B₀, ψ u ≤ ψ i) →
      ∃ B : Finset ι, B₀ ⊆ B ∧ B ⊆ U ∪ B₀ ∧ LinearIndepOn K b (B : Set ι) ∧
        (∀ u ∈ U, b u ∈ Submodule.span K (b '' (B : Set ι))) ∧
        (∀ u ∈ U, ∀ l : ι →₀ K, (l.support : Set ι) ⊆ (B : Set ι) →
          Finsupp.linearCombination K b l = b u → ∀ i ∈ l.support, ψ u ≤ ψ i) by
    obtain ⟨B, _, hBS, hli, hspan, hdom⟩ :=
      hrec S.card S ∅ rfl (Finset.disjoint_empty_right S)
        (by rw [Finset.coe_empty]; exact linearIndepOn_empty K b)
        (fun _ _ _ hi ↦ absurd hi (Finset.notMem_empty _))
    rw [Finset.union_empty] at hBS
    refine ⟨B, hBS, hli, hspan, fun j hj c hc hjc hsub ↦ ?_⟩
    have hcj_ne : c j ≠ 0 := Finsupp.mem_support_iff.mp hjc
    let l : ι →₀ K := -(c j)⁻¹ • c.erase j
    have hl_supp : (l.support : Set ι) ⊆ (B : Set ι) := fun i hi ↦ by
      have hi' : i ∈ (c.erase j).support := Finsupp.support_smul hi
      rw [Finsupp.support_erase, Finset.mem_erase] at hi'
      exact Finset.mem_coe.mpr ((Finset.mem_insert.mp (hsub hi'.2)).resolve_left hi'.1)
    have hl_comb : Finsupp.linearCombination K b l = b j := by
      have h0 : Finsupp.linearCombination K b c = 0 := hc
      have hsplit : c = Finsupp.single j (c j) + c.erase j := by
        ext x
        by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxj]
      rw [hsplit, map_add, Finsupp.linearCombination_single] at h0
      have heq : c j • b j = - Finsupp.linearCombination K b (c.erase j) :=
        eq_neg_of_add_eq_zero_left h0
      rw [map_smul, neg_smul, ← smul_neg, ← heq, inv_smul_smul₀ hcj_ne]
    have hl_eq_supp : l.support = c.support.erase j := by
      rw [Finsupp.support_smul_eq (neg_ne_zero.mpr (inv_ne_zero hcj_ne)), Finsupp.support_erase]
    have hall_le : ∀ i ∈ c.support.erase j, ψ j ≤ ψ i :=
      fun i hi ↦ hdom j hj l hl_supp hl_comb i (hl_eq_supp.symm ▸ hi)
    obtain ⟨c₀, hc₀, hj₀, hsub₀⟩ := exists_isLinearCircuit_subset_support K hc hjc
    have hbnd := (mem_tropBendingLocus_linearRelationPoly_iff K).mp (hcirc c₀ hc₀) j hj₀
    refine ⟨fun hψ0 i hi ↦ IdempotentSemiring.zero_le_iff.mp (hψ0 ▸ hall_le i hi),
      fun hψ_ne ↦ ?_, hall_le⟩
    rcases hbnd with h0 | ⟨i, hi₀, hij, hle⟩
    · exact absurd h0 hψ_ne
    · have hi_er : i ∈ c.support.erase j := Finset.mem_erase.mpr ⟨hij, hsub₀ hi₀⟩
      exact ⟨i, hi_er, le_antisymm hle (hall_le i hi_er)⟩
  intro n
  induction n with
  | zero =>
    intro U B₀ hcard _ hli _
    rw [Finset.card_eq_zero.mp hcard]
    exact ⟨B₀, Finset.Subset.refl _, by simp, hli, by simp, by simp⟩
  | succ n ih =>
    intro U B₀ hcard hdisj hli hprev
    obtain ⟨u₀, hu₀, hmax⟩ := U.exists_max_image ψ (Finset.card_pos.mp (hcard ▸ Nat.succ_pos n))
    let U' : Finset ι := U.erase u₀
    have hcard' : U'.card = n := by
      have her := Finset.card_erase_add_one hu₀
      change U'.card + 1 = U.card at her
      omega
    by_cases hmem_span : b u₀ ∈ Submodule.span K (b '' (B₀ : Set ι))
    · obtain ⟨l₀, hl₀_supp, hl₀_eq⟩ :=
        (Finsupp.mem_span_image_iff_linearCombination K).mp hmem_span
      have hl₀_sub : (l₀.support : Set ι) ⊆ (B₀ : Set ι) :=
        (Finsupp.mem_supported K l₀).mp hl₀_supp
      obtain ⟨B, hB₀B, hBU', hliB, hspanU', hdomU'⟩ :=
        ih U' B₀ hcard' (hdisj.mono_left (Finset.erase_subset u₀ U)) hli
          (fun u hu i hi ↦ hprev u (Finset.mem_of_mem_erase hu) i hi)
      refine ⟨B, hB₀B, hBU'.trans (Finset.union_subset_union_left (Finset.erase_subset u₀ U)),
        hliB, ?_, ?_⟩
      · intro u hu
        rcases eq_or_ne u₀ u with rfl | hne
        · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hB₀B)) hmem_span
        · exact hspanU' u (Finset.mem_erase.mpr ⟨hne.symm, hu⟩)
      · intro u hu l hl_supp hl_eq i hi
        rcases eq_or_ne u₀ u with rfl | hne
        · have hl_eq' : l = l₀ := by
            have hdiff : Finsupp.linearCombination K b (l - l₀) = 0 := by
              rw [map_sub, hl_eq, hl₀_eq, sub_self]
            have hsupp_diff : ((l - l₀).support : Set ι) ⊆ (B : Set ι) := fun x hx ↦ by
              rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hxl | hxl₀
              · exact hl_supp hxl
              · exact Finset.coe_subset.mpr hB₀B (hl₀_sub hxl₀)
            exact sub_eq_zero.mp
              ((linearIndepOn_iff.mp hliB) (l - l₀) ((Finsupp.mem_supported K _).mpr hsupp_diff)
                hdiff)
          subst hl_eq'
          exact hprev u₀ hu₀ i (hl₀_sub hi)
        · exact hdomU' u (Finset.mem_erase.mpr ⟨hne.symm, hu⟩) l hl_supp hl_eq i hi
    · let B₁ : Finset ι := insert u₀ B₀
      have hdisj₁ : Disjoint U' B₁ :=
        Finset.disjoint_insert_right.mpr
          ⟨Finset.notMem_erase u₀ U, hdisj.mono_left (Finset.erase_subset u₀ U)⟩
      have hli₁ : LinearIndepOn K b (B₁ : Set ι) := by
        rw [Finset.coe_insert]; exact hli.insert hmem_span
      have hprev₁ : ∀ u ∈ U', ∀ i ∈ B₁, ψ u ≤ ψ i := fun u hu i hi ↦ by
        have huU : u ∈ U := Finset.mem_of_mem_erase hu
        rcases Finset.mem_insert.mp hi with rfl | hiB₀
        · exact hmax u huU
        · exact hprev u huU i hiB₀
      obtain ⟨B, hB₁B, hBU', hliB, hspanU', hdomU'⟩ :=
        ih U' B₁ hcard' hdisj₁ hli₁ hprev₁
      have hBU : B ⊆ U ∪ B₀ := fun x hx ↦ by
        rcases Finset.mem_union.mp (hBU' hx) with hxU' | hxB₁
        · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hxU')
        · rcases Finset.mem_insert.mp hxB₁ with rfl | hxB₀
          · exact Finset.mem_union_left _ hu₀
          · exact Finset.mem_union_right _ hxB₀
      refine ⟨B, (Finset.subset_insert u₀ B₀).trans hB₁B, hBU, hliB, ?_, ?_⟩
      · intro u hu
        rcases eq_or_ne u₀ u with rfl | hne
        · exact Submodule.subset_span ⟨u₀, hB₁B (Finset.mem_insert_self u₀ B₀), rfl⟩
        · exact hspanU' u (Finset.mem_erase.mpr ⟨hne.symm, hu⟩)
      · intro u hu l hl_supp hl_eq i hi
        rcases eq_or_ne u₀ u with rfl | hne
        · have hu₀B : u₀ ∈ B := hB₁B (Finset.mem_insert_self u₀ B₀)
          have hl_single : l = Finsupp.single u₀ 1 := by
            have hdiff : Finsupp.linearCombination K b (l - Finsupp.single u₀ 1) = 0 := by
              rw [map_sub, hl_eq, Finsupp.linearCombination_single, one_smul, sub_self]
            have hsupp_diff : ((l - Finsupp.single u₀ 1).support : Set ι) ⊆ (B : Set ι) :=
              fun x hx ↦ by
                rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hxl | hxs
                · exact hl_supp hxl
                · rw [Finsupp.support_single u₀ one_ne_zero, Finset.mem_singleton] at hxs
                  exact hxs ▸ hu₀B
            exact sub_eq_zero.mp
              ((linearIndepOn_iff.mp hliB) _ ((Finsupp.mem_supported K _).mpr hsupp_diff) hdiff)
          subst hl_single
          rw [Finsupp.support_single u₀ one_ne_zero, Finset.mem_singleton] at hi
          exact hi ▸ le_rfl
        · exact hdomU' u (Finset.mem_erase.mpr ⟨hne.symm, hu⟩) l hl_supp hl_eq i hi

/-- Membership in `linearPresentationIdeal K b` is witnessed over a finite sum of generators. -/
private theorem exists_finset_sum_of_mem_linearPresentationIdeal {b : ι → E}
    {p : MvPolynomial ι K} (hp : p ∈ linearPresentationIdeal K b) :
    ∃ (m : ℕ) (q : Fin m → MvPolynomial ι K) (c : Fin m → ι →₀ K),
      (∀ r : Fin m, c r ∈ linearRelationSubmodule K b) ∧
      p = ∑ r : Fin m, q r * linearRelationPoly K (c r) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨1, fun _ ↦ 1, fun _ ↦ c, fun _ ↦ hc, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m₁, q₁, c₁, hc₁, rfl⟩ := ihx
    obtain ⟨m₂, q₂, c₂, hc₂, rfl⟩ := ihy
    refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.append c₁ c₂, ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [Fin.append_left]; exact hc₁ i
      · rw [Fin.append_right]; exact hc₂ i
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | smul a x _ ihx =>
    obtain ⟨m, q, c, hc, rfl⟩ := ihx
    refine ⟨m, fun r ↦ a * q r, c, hc, ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc a (q r) _).symm

/-- `tropBendingLocus` depends only on the weights of variables appearing in `p.vars`. -/
private theorem mem_tropBendingLocus_congr_vars {R σ O : Type*} [CommRing R]
    [IdempotentSemiring O] {p : MvPolynomial σ R} {ψ₁ ψ₂ : σ → O}
    (hvars : ∀ s ∈ p.vars, ψ₁ s = ψ₂ s) :
    ψ₁ ∈ MvPolynomial.tropBendingLocus O p ↔ ψ₂ ∈ MvPolynomial.tropBendingLocus O p := by
  classical
  have heval : ∀ n ∈ p.support,
      MvPolynomial.tropMonomialEval ψ₁ n = MvPolynomial.tropMonomialEval ψ₂ n := fun n hn ↦ by
    rw [MvPolynomial.tropMonomialEval_def, MvPolynomial.tropMonomialEval_def, Finsupp.prod,
      Finsupp.prod]
    exact Finset.prod_congr rfl fun s hs ↦
      by rw [hvars s ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨n, hn, hs⟩)]
  simp only [MvPolynomial.mem_tropBendingLocus_iff]
  refine forall₂_congr fun m _ ↦ ?_
  rw [IdempotentSemiring.tsum_congr heval,
    IdempotentSemiring.tsum_congr fun n hn ↦ heval n (Finset.mem_of_mem_erase hn)]

/-- Finite-subset polynomial weight-valuation realization for a tuple `ψ` satisfying all linear
circuit bending conditions on `b`. -/
private theorem exists_weightValuation_realization {b : ι → E}
    {ψ : ι → MinTropical (WithTop Γ)}
    (hcirc : ∀ c : ι →₀ K, IsLinearCircuit K b c →
      ψ ∈ MvPolynomial.tropBendingLocus (MinTropical (WithTop Γ)) (linearRelationPoly K c))
    (S : Finset ι) :
    ∃ (Bfin : Finset ι) (γB : Bfin → Γ) (bTilde : ι → MvPolynomial Bfin K)
      (ψS : Submodule.span K (b '' (S : Set ι)) →ₗ[K] MvPolynomial Bfin K),
      (∀ j ∈ S, MvPolynomial.weightValuation K γB (bTilde j) = ψ j) ∧
      (∀ i : ι, (hi : i ∈ (S : Set ι)) →
        bTilde i = ψS ⟨b i, Submodule.subset_span ⟨i, hi, rfl⟩⟩) := by
  classical
  obtain ⟨B, _, hliB, hspanS, hrelS⟩ := exists_greedy_basis_subset K hcirc S
  let Bfin : Finset ι := B.filter (fun i ↦ ψ i ≠ 0)
  have hγ_mem : ∀ u : Bfin, ∃ g : Γ, ψ u.1 = MinTropical.trop (g : WithTop Γ) := fun u ↦ by
    have hu_ne : ψ u.1 ≠ 0 := (Finset.mem_filter.mp u.2).2
    cases hval : MinTropical.untrop (ψ u.1) with
    | top => exact absurd (MinTropical.untrop_injective hval) hu_ne
    | coe g => exact ⟨g, MinTropical.untrop_injective hval⟩
  let γB : Bfin → Γ := fun u ↦ Classical.choose (hγ_mem u)
  have hγB_spec : ∀ u : Bfin, MinTropical.trop (γB u : WithTop Γ) = ψ u.1 :=
    fun u ↦ (Classical.choose_spec (hγ_mem u)).symm
  have hspanS_range :
      ∀ j ∈ S, b j ∈ Submodule.span K (Set.range (fun i : B ↦ b i.1)) := fun j hj ↦ by
    have himg_eq : Set.range (fun i : B ↦ b i.1) = b '' (B : Set ι) :=
      Set.range_comp b (Subtype.val : B → ι) ▸ congrArg (b '' ·) Subtype.range_coe
    rw [himg_eq]; exact hspanS j hj
  let basisB : Module.Basis B K (Submodule.span K (Set.range (fun i : B ↦ b i.1))) :=
    Module.Basis.span hliB
  let imgB : B → MvPolynomial Bfin K := fun i ↦
    if hi : ψ i.1 ≠ 0 then MvPolynomial.X ⟨i.1, Finset.mem_filter.mpr ⟨i.2, hi⟩⟩ else 0
  let φ : Submodule.span K (Set.range (fun i : B ↦ b i.1)) →ₗ[K] MvPolynomial Bfin K :=
    basisB.constr K imgB
  have himgB_pos : ∀ (u : B) (hu : ψ u.1 ≠ 0),
      imgB u = MvPolynomial.X ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu⟩⟩ :=
    fun _ hu ↦ dite_eq_left hu
  have himgB_neg : ∀ (u : B), ψ u.1 = 0 → imgB u = 0 :=
    fun _ hu ↦ dite_eq_right (not_not.mpr hu)
  let bTilde : ι → MvPolynomial Bfin K := fun j ↦
    if hj : j ∈ S then φ ⟨b j, hspanS_range j hj⟩ else 0
  let tv : TropicalValuation K (MvPolynomial Bfin K) (MinTropical (WithTop Γ)) :=
    MvPolynomial.weightValuation K γB
  let ψS : Submodule.span K (b '' (S : Set ι)) →ₗ[K] MvPolynomial Bfin K :=
    φ.comp (Submodule.inclusion (by
      rw [Submodule.span_le]; rintro _ ⟨i, hiS, rfl⟩; exact hspanS_range i hiS))
  refine ⟨Bfin, γB, bTilde, ψS, ?_, fun i (hiS : i ∈ S) ↦ dite_eq_left hiS⟩
  intro j hj
  have hbT : bTilde j = φ ⟨b j, hspanS_range j hj⟩ := dite_eq_left hj
  rw [hbT]
  by_cases hjB : j ∈ B
  · have hb_eq : (⟨b j, hspanS_range j hj⟩ :
        Submodule.span K (Set.range (fun x : B ↦ b x.1))) = basisB ⟨j, hjB⟩ :=
      Subtype.ext (Module.Basis.coe_span_apply hliB ⟨j, hjB⟩).symm
    rw [hb_eq, Module.Basis.constr_basis]
    by_cases hj0 : ψ j ≠ 0
    · rw [himgB_pos ⟨j, hjB⟩ hj0, MvPolynomial.weightValuation_X,
        hγB_spec ⟨j, Finset.mem_filter.mpr ⟨hjB, hj0⟩⟩]
    · push Not at hj0; rw [himgB_neg ⟨j, hjB⟩ hj0, TropicalValuation.map_zero, hj0]
  · let xj : Submodule.span K (Set.range (fun x : B ↦ b x.1)) := ⟨b j, hspanS_range j hj⟩
    let reprj : B →₀ K := basisB.repr xj
    let c : ι →₀ K := Finsupp.single j (-1) + reprj.mapDomain Subtype.val
    have hc_rel : c ∈ linearRelationSubmodule K b := by
      rw [mem_linearRelationSubmodule_iff, map_add, Finsupp.linearCombination_single,
        neg_one_smul, Finsupp.linearCombination_mapDomain]
      have hlin : (Finsupp.linearCombination K basisB reprj : E) = b j :=
        congrArg Subtype.val (basisB.linearCombination_repr xj)
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hlin
      have hsum_repr : Finsupp.linearCombination K (b ∘ Subtype.val) reprj = b j := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum, ← hlin]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [SetLike.val_smul]
        exact congrArg (reprj u • ·) (Module.Basis.coe_span_apply hliB u).symm
      rw [hsum_repr, neg_add_cancel]
    have hmap_supp :
        (reprj.mapDomain Subtype.val).support = reprj.support.image Subtype.val :=
      Finsupp.mapDomain_support_of_injective Subtype.val_injective reprj
    have hj_not_map : j ∉ (reprj.mapDomain Subtype.val).support := by
      rw [hmap_supp, Finset.mem_image]; rintro ⟨⟨_, hiB⟩, _, rfl⟩; exact hjB hiB
    have hjc : j ∈ c.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hj_not_map, add_zero]
      exact neg_ne_zero.mpr one_ne_zero
    have hc_sub : c.support ⊆ insert j B := fun i hi ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hi) with his | him
      · rw [Finsupp.support_single j (neg_ne_zero.mpr one_ne_zero), Finset.mem_singleton] at his
        exact his ▸ Finset.mem_insert_self j B
      · obtain ⟨⟨_, hi'B⟩, _, rfl⟩ := Finset.mem_image.mp (hmap_supp ▸ him)
        exact Finset.mem_insert_of_mem hi'B
    have herase_eq : c.support.erase j = reprj.support.image Subtype.val := by
      ext i; rw [Finset.mem_erase, Finsupp.mem_support_iff]
      by_cases hij : i = j
      · subst hij; simp only [ne_eq, not_true_eq_false, false_and, Finset.mem_image, false_iff]
        rintro ⟨⟨_, hkB⟩, _, rfl⟩; exact hjB hkB
      · change (i ≠ j ∧ (Finsupp.single j (-1) i + (reprj.mapDomain Subtype.val) i ≠ 0)) ↔ _
        rw [Finsupp.single_eq_of_ne hij, zero_add, ← Finsupp.mem_support_iff, hmap_supp]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hij, h⟩⟩
    obtain ⟨hzero_case, hne_case, hall_le⟩ := hrelS j hj c hc_rel hjc hc_sub
    have hφ_expand : φ xj = ∑ u ∈ reprj.support, reprj u • imgB u := by
      nth_rw 1 [← basisB.linearCombination_repr xj]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, Module.Basis.constr_basis]
    change tv (φ xj) = ψ j; rw [hφ_expand]
    by_cases hj0 : ψ j = 0
    · have hall0 : ∀ u ∈ reprj.support, imgB u = 0 := fun u hu ↦
        himgB_neg u (hzero_case hj0 u.1 (herase_eq ▸ Finset.mem_image_of_mem _ hu))
      rw [Finset.sum_eq_zero fun u hu ↦ by rw [hall0 u hu, smul_zero],
        TropicalValuation.map_zero, hj0]
    · obtain ⟨i₀, hi₀_er, hi₀_eq⟩ := hne_case hj0
      obtain ⟨u₀, hu₀_supp, rfl⟩ := Finset.mem_image.mp (herase_eq ▸ hi₀_er)
      have hψu₀_ne : ψ u₀.1 ≠ 0 := hi₀_eq.symm ▸ hj0
      let u₀_fin : Bfin := ⟨u₀.1, Finset.mem_filter.mpr ⟨u₀.2, hψu₀_ne⟩⟩
      have hle_low : ψ j ≤ tv (∑ u ∈ reprj.support, reprj u • imgB u) := by
        refine le_trans ?_
          (tv.toTropicalPrevaluation.tsum_le_map_sum reprj.support (fun u ↦ reprj u • imgB u))
        rw [IdempotentSemiring.le_tsum_iff]; intro u hu
        rw [TropicalValuation.toTropicalPrevaluation_apply,
          tv.map_smul_of_ne_zero (Finsupp.mem_support_iff.mp hu)]
        by_cases hu0 : ψ u.1 ≠ 0
        · rw [himgB_pos u hu0]; change ψ j ≤ MvPolynomial.weightValuation K γB _
          rw [MvPolynomial.weightValuation_X, hγB_spec ⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu0⟩⟩]
          exact hall_le u.1 (herase_eq ▸ Finset.mem_image_of_mem _ hu)
        · push Not at hu0; rw [himgB_neg u hu0, TropicalValuation.map_zero]
          exact IdempotentSemiring.le_zero _
      have hcoeff_u₀ :
          (∑ u ∈ reprj.support, reprj u • imgB u).coeff (Finsupp.single u₀_fin 1) = reprj u₀ := by
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u₀]
        · rw [himgB_pos u₀ hψu₀_ne, MvPolynomial.coeff_smul, smul_eq_mul,
            MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
        · intro u _ hu_ne
          by_cases hu0 : ψ u.1 ≠ 0
          · have huf_ne : (⟨u.1, Finset.mem_filter.mpr ⟨u.2, hu0⟩⟩ : Bfin) ≠ u₀_fin :=
              fun h ↦ hu_ne (Subtype.ext (congrArg (Subtype.val : Bfin → ι) h))
            rw [himgB_pos u hu0, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X,
              ite_eq_right (fun h ↦ huf_ne (Finsupp.single_left_injective one_ne_zero h)),
              mul_zero]
          · push Not at hu0; rw [himgB_neg u hu0, smul_zero]; rfl
        · exact fun hnot ↦ absurd hu₀_supp hnot
      have hm_mem : Finsupp.single u₀_fin 1 ∈
          (∑ u ∈ reprj.support, reprj u • imgB u).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_u₀]; exact Finsupp.mem_support_iff.mp hu₀_supp
      have hle_high : tv (∑ u ∈ reprj.support, reprj u • imgB u) ≤ ψ j := by
        have hmem_le : tv (∑ u ∈ reprj.support, reprj u • imgB u) ≤
            MvPolynomial.tropMonomialEval (fun s ↦ MinTropical.trop (γB s : WithTop Γ))
              (Finsupp.single u₀_fin 1) := by
          change MvPolynomial.weightValuation K γB _ ≤ _
          rw [MvPolynomial.weightValuation_apply]; exact IdempotentSemiring.tsum_le_of_mem hm_mem
        rw [MvPolynomial.tropMonomialEval_single, pow_one, hγB_spec u₀_fin] at hmem_le
        exact hmem_le.trans_eq hi₀_eq
      exact le_antisymm hle_high hle_low

/-- **Circuit tropical basis theorem for `linearPresentationIdeal`**: over a field `K` and any
linearly ordered additive commutative group `Γ`, `{linearRelationPoly K c | IsLinearCircuit K b c}`
forms a tropical basis of `linearPresentationIdeal K b` over `MinTropical (WithTop Γ)`. -/
theorem isTropicalBasis_linearCircuits (b : ι → E) :
    MvPolynomial.IsTropicalBasis (MinTropical (WithTop Γ)) (linearPresentationIdeal K b)
      {p : MvPolynomial ι K |
        ∃ c : ι →₀ K, IsLinearCircuit K b c ∧ p = linearRelationPoly K c} := by
  classical
  refine MvPolynomial.IsTropicalBasis.of_subset ?_ fun ψ hψ ↦ ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact linearRelationPoly_mem_linearPresentationIdeal K hc.1
  · have hcirc : ∀ c : ι →₀ K, IsLinearCircuit K b c →
        ψ ∈ MvPolynomial.tropBendingLocus (MinTropical (WithTop Γ)) (linearRelationPoly K c) :=
      fun c hc ↦ Set.mem_iInter₂.mp hψ (linearRelationPoly K c) ⟨c, hc, rfl⟩
    rw [MvPolynomial.mem_tropVariety_iff]
    intro p hp
    obtain ⟨m_gen, q_gen, c_gen, hc_gen, hp_sum⟩ :=
      exists_finset_sum_of_mem_linearPresentationIdeal K hp
    let S : Finset ι :=
      p.vars ∪ Finset.univ.biUnion (fun r : Fin m_gen ↦ (c_gen r).support)
    obtain ⟨Bfin, γB, bTilde, ψS, hval_eq, hbTilde_eq⟩ :=
      exists_weightValuation_realization K hcirc S
    have haeval_p : MvPolynomial.aeval bTilde p = 0 := by
      rw [hp_sum, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [map_mul]
      have hc_supp_S : ((c_gen r).support : Set ι) ⊆ (S : Set ι) := fun i hi ↦
        Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hi⟩))
      have hrel0 : MvPolynomial.aeval bTilde (linearRelationPoly K (c_gen r)) = 0 :=
        aeval_linearRelationPoly_eq_zero_of_linearMap K ψS hbTilde_eq (hc_gen r) hc_supp_S
      rw [hrel0, mul_zero]
    have hp_ker : p ∈ RingHom.ker (MvPolynomial.aeval (R := K) bTilde).toRingHom := haeval_p
    have hbnd_tilde := MvPolynomial.mem_tropVariety_iff.mp
      ((MvPolynomial.weightValuation K γB).mem_tropVariety_ker_aeval bTilde) p hp_ker
    exact (mem_tropBendingLocus_congr_vars fun s hs ↦
      hval_eq s (Finset.mem_union_left _ hs)).mp hbnd_tilde

/-- **Pointwise function-semiring circuit tropical basis theorem**: for every type `α`, the circuit
linear forms of `b : ι → E` form a tropical basis of `linearPresentationIdeal K b` over
`α → MinTropical (WithTop Γ)`. -/
theorem isTropicalBasis_linearCircuits_pi (b : ι → E) (α : Type*) :
    MvPolynomial.IsTropicalBasis (α → MinTropical (WithTop Γ)) (linearPresentationIdeal K b)
      {p : MvPolynomial ι K |
        ∃ c : ι →₀ K, IsLinearCircuit K b c ∧ p = linearRelationPoly K c} :=
  (isTropicalBasis_linearCircuits K (Γ := Γ) b).pi α

end CircuitTropicalBasis

/-! ### Non-Vacuity and Non-Tautology Witnesses Over `ℚ` -/

section Witnesses

/-- Non-vacuity and non-tautology witness on `Fin 3 → (Fin 2 → ℚ)` for `b = (![1, 0], ![0, 1],
![1, 1])` witnessing `IsLinearCircuit`, `bergmanFan`, `IsCompatibleBasis`, and
`IsTropicalBasis`. -/
theorem exists_linearSpace_circuit_witness_rat :
    let b : Fin 3 → (Fin 2 → ℚ) := ![![1, 0], ![0, 1], ![1, 1]]
    let c₀ : Fin 3 →₀ ℚ :=
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 (-1)
    let F : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := fun a ↦
      Submodule.span ℚ ({b ⟨a.1, by omega⟩} : Set (Fin 2 → ℚ))
    IsLinearCircuit ℚ b c₀ ∧
      ¬ IsLinearCircuit ℚ b (Finsupp.single 0 1) ∧
      (![(0 : ℤ), 0, 1] ∈ bergmanFan ℚ b) ∧
      (![(0 : ℤ), 1, 1] ∉ bergmanFan ℚ b) ∧
      IsCompatibleBasis ℚ b F ({0, 1} : Set (Fin 3)) ∧
      ¬ IsCompatibleBasis ℚ b F ({0, 2} : Set (Fin 3)) ∧
      MvPolynomial.IsTropicalBasis (MinTropical (WithTop ℤ)) (linearPresentationIdeal ℚ b)
        {p | ∃ c, IsLinearCircuit ℚ b c ∧ p = linearRelationPoly ℚ c} := by
  intro b c₀ F
  have hc₀_eval : ∀ i : Fin 3, c₀ i = ![1, 1, -1] i := fun i ↦ by fin_cases i <;> simp [c₀]
  have hc₀_supp : c₀.support = {0, 1, 2} := by
    ext i; rw [Finsupp.mem_support_iff, hc₀_eval]; fin_cases i <;> simp
  have hc₀_rel : c₀ ∈ linearRelationSubmodule ℚ b := by
    rw [mem_linearRelationSubmodule_iff_sum, hc₀_supp]
    ext a; fin_cases a <;> simp [hc₀_eval, b]
  have hrel_iff : ∀ d : Fin 3 →₀ ℚ,
      d ∈ linearRelationSubmodule ℚ b ↔ d 0 = -d 2 ∧ d 1 = -d 2 := by
    intro d
    rw [mem_linearRelationSubmodule_iff]
    have hsum : Finsupp.linearCombination ℚ b d = d 0 • b 0 + d 1 • b 1 + d 2 • b 2 := by
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype d (fun i a ↦ a • b i) (fun i ↦ zero_smul ℚ (b i)),
        Fin.sum_univ_three]
    rw [hsum, funext_iff, Fin.forall_fin_two]
    have hb20 : b 2 0 = 1 := rfl
    have hb21 : b 2 1 = 1 := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb20, hb21, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, zero_add]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨eq_neg_of_add_eq_zero_left h0, eq_neg_of_add_eq_zero_left h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hc₀_circ : IsLinearCircuit ℚ b c₀ := by
    refine ⟨hc₀_rel, Finsupp.support_nonempty_iff.mp ⟨0, by rw [hc₀_supp]; simp⟩, ?_⟩
    intro d hd hd_ne _
    obtain ⟨hd0, hd1⟩ := (hrel_iff d).mp hd
    have hd2 : d 2 ≠ 0 := fun hz ↦ hd_ne (by ext i; fin_cases i <;> simp [hd0, hd1, hz])
    ext i; rw [hc₀_supp, Finsupp.mem_support_iff]; fin_cases i <;> simp [hd0, hd1, hd2]
  refine ⟨hc₀_circ, ?_, ?_, ?_, ?_, ?_, isTropicalBasis_linearCircuits ℚ b⟩
  · intro h
    have h01 := (hrel_iff (Finsupp.single 0 1)).mp h.1
    simp at h01
  · rw [mem_bergmanFan_iff_forall_isLinearCircuit]
    intro c hc j hj
    have hc_supp : c.support = {0, 1, 2} :=
      (hc₀_circ.2.2 hc.1 hc.2.1 (by intro i _; rw [hc₀_supp]; fin_cases i <;> simp)).trans
        hc₀_supp
    rw [hc_supp] at hj ⊢
    fin_cases j
    · exact ⟨1, by simp, by decide, by decide⟩
    · exact ⟨0, by simp, by decide, by decide⟩
    · exact ⟨0, by simp, by decide, by decide⟩
  · intro hmem
    obtain ⟨i, hi, hij, hle⟩ :=
      (mem_bergmanFan_iff ℚ).mp hmem c₀ hc₀_rel 0 (by rw [hc₀_supp]; simp)
    rw [hc₀_supp] at hi
    fin_cases i
    · exact hij rfl
    · simp at hle
    · simp at hle
  · refine ⟨?_, ?_, ?_⟩
    · rw [linearIndepOn_iff]
      intro l hl hcomb
      have hl2 : l 2 = 0 := by
        by_contra h2
        have hmem2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
          (Finsupp.mem_supported ℚ l).mp hl (Finsupp.mem_support_iff.mpr h2)
        simp at hmem2
      obtain ⟨hl0, hl1⟩ := (hrel_iff l).mp hcomb
      ext i; fin_cases i <;> simp [hl0, hl1, hl2]
    · rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • b 0 + v 1 • b 1 := by ext a; fin_cases a <;> simp [b]
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩))
    · intro a
      rw [isCompatiblySpannedOn_iff_le]
      fin_cases a
      · refine Submodule.span_mono fun x hx ↦ ?_
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨0, ⟨by simp, Submodule.subset_span rfl⟩, rfl⟩
      · refine Submodule.span_mono fun x hx ↦ ?_
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨1, ⟨by simp, Submodule.subset_span rfl⟩, rfl⟩
  · intro hcomp
    have hF1 := (isCompatiblySpannedOn_iff ℚ).mp (hcomp.2.2 1)
    have hb1_mem : b 1 ∈ F 1 := Submodule.subset_span rfl
    rw [← hF1] at hb1_mem
    have hsub : {x : Fin 2 → ℚ | ∃ i ∈ ({0, 2} : Set (Fin 3)), b i = x ∧ x ∈ F 1} = ∅ := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, rfl | rfl, rfl, hmem⟩
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have h0 := congrFun hc 0; simp [b] at h0
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have h0 := congrFun hc 0; simp [b] at h0
    rw [hsub, Submodule.span_empty, Submodule.mem_bot] at hb1_mem
    have h1 := congrFun hb1_mem 1
    simp [b] at h1

end Witnesses

end Module
