module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.FunLeft

import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Finite-Dimensionality of Simple Modules over Left-Finite Extensions and Virtually Abelian Groups

This module establishes finite-dimensionality and explicit dimension bounds for simple modules and
irreducible representations along noncentral algebra extensions `f : B →ₐ[k] A` that are finitely
generated as left `B`-modules, culminating in the Hall–Moore theorem for virtually abelian groups
and its sharpness witness on `Equiv.Perm (Fin 3)`:

- **Frobenius coinduction embedding**: when `s : Finset A` spans `A` as a left `B`-module along
  `f : B →ₐ[k] A`, every simple left `A`-module `V` admits a maximal proper `B`-submodule `M₀`
  with simple quotient `V ⧸ M₀` and an injective `k`-linear map `V →ₗ[k] (s → V ⧸ M₀)`
  (`PaperLib.IsSimpleModule.exists_simple_quotient_and_injective_pi_of_left_span`), yielding
  finite-dimensionality (`PaperLib.IsSimpleModule.finiteDimensional_of_algHom_left_finite`) and
  the multiplicative dimension bound `Module.finrank k V ≤ s.card * m`
  (`PaperLib.IsSimpleModule.finrank_le_card_mul_of_algHom_left_span`).
- **Extensions over commutative finite-type algebras**: combining Zariski's lemma with the
  coinduction embedding proves that if `B` is a commutative finite-type `k`-algebra and `A` is a
  finitely generated left `B`-module via `f : B →ₐ[k] A`, then every simple left `A`-module is
  finite-dimensional over `k`
  (`PaperLib.IsSimpleModule.finiteDimensional_of_algHom_comm_finiteType`), with sharp upper bounds
  `s.card` and `Module.finrank B A` when `k` is algebraically closed
  (`PaperLib.IsSimpleModule.finrank_le_card_of_algHom_comm_finiteType_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_le_finrank_of_algHom_comm_finiteType_of_isAlgClosed`).
- **Finite-index subgroups and Hall–Moore theorem**: using the right-coset basis of `k[G]` over
  `k[H]` (`TauCeti.MonoidAlgebra.basisCosets`), irreducibility bounds descend along finite-index
  subgroups (`PaperLib.IsSimpleModule.finiteDimensional_of_subgroup_finiteIndex`,
  `PaperLib.Representation.IsIrreducible.finiteDimensional_of_finiteIndex`,
  `PaperLib.Representation.IsIrreducible.finrank_le_index_mul_of_finiteIndex`). When `H` is
  finitely generated, commutative, and of finite index in `G`, every irreducible representation
  of `G` over any field `k` is finite-dimensional
  (`PaperLib.IsSimpleModule.finiteDimensional_of_virtuallyAbelian`,
  `PaperLib.Representation.IsIrreducible.finiteDimensional_of_virtuallyAbelian`), and has dimension
  at most `H.index` when `k` is algebraically closed
  (`PaperLib.IsSimpleModule.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed`,
  `PaperLib.Representation.IsIrreducible.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed`).
- **Sharpness and separation on `S₃`**: for `G = Equiv.Perm (Fin 3)` and
  `H = alternatingGroup (Fin 3)` of index `2`, the `2`-dimensional standard reflection
  representation `PaperLib.Representation.stdReflection k 3` on
  `PaperLib.Representation.zeroSumSubmodule k 3` attains `Module.finrank k V = 2 = H.index` while
  `H.index < Module.finrank k V ^ 2`, whereas the `3`-dimensional permutation representation on
  `Fin 3 → k` is reducible (`PaperLib.Representation.not_isIrreducible_funLeft_trivial`,
  `PaperLib.Representation.virtuallyAbelian_sharpness_perm_fin_three`).

## Main definitions

- `PaperLib.Representation.zeroSumSubmodule`: the trace-zero hyperplane
  `{v : Fin n → k | ∑ i, v i = 0}` inside `Fin n → k`.
- `PaperLib.Representation.stdReflection`: the standard reflection representation of
  `Equiv.Perm (Fin n)` on `PaperLib.Representation.zeroSumSubmodule k n`.

## Main results

- `PaperLib.RingHom.span_finset_toModule_eq_top_iff`, `PaperLib.IsScalarTower.of_algHom_compHom`:
  left-spanning characterization and scalar-tower compatibility for restricted `B`-module
  structures.
- `PaperLib.IsSimpleModule.exists_simple_quotient_and_injective_pi_of_left_span`: Frobenius
  coinduction embedding of a simple `A`-module into a finite product of copies of a simple
  `B`-quotient.
- `PaperLib.IsSimpleModule.finiteDimensional_of_algHom_left_finite`,
  `PaperLib.IsSimpleModule.finrank_le_card_mul_of_algHom_left_span`: finite-dimensionality and rank
  bounds along left-finite algebra homomorphisms.
- `PaperLib.IsSimpleModule.finiteDimensional_of_algHom_comm_finiteType`,
  `PaperLib.IsSimpleModule.finrank_le_card_of_algHom_comm_finiteType_of_isAlgClosed`,
  `PaperLib.IsSimpleModule.finrank_le_finrank_of_algHom_comm_finiteType_of_isAlgClosed`: simple
  modules over algebras left-finite over a commutative finite-type `k`-algebra.
- `PaperLib.IsSimpleModule.finiteDimensional_of_subgroup_finiteIndex`,
  `PaperLib.IsSimpleModule.finrank_le_index_mul_of_subgroup_finiteIndex`,
  `PaperLib.Representation.IsIrreducible.finiteDimensional_of_finiteIndex`,
  `PaperLib.Representation.IsIrreducible.finrank_le_index_mul_of_finiteIndex`: descent of
  finite-dimensional irreducibility bounds to finite-index subgroups.
- `PaperLib.IsSimpleModule.finiteDimensional_of_virtuallyAbelian`,
  `PaperLib.Representation.IsIrreducible.finiteDimensional_of_virtuallyAbelian`,
  `PaperLib.IsSimpleModule.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed`,
  `PaperLib.Representation.IsIrreducible.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed`: the
  Hall–Moore theorem for virtually abelian groups.
- `PaperLib.Representation.isIrreducible_stdReflection_three`,
  `PaperLib.Representation.not_isIrreducible_funLeft_trivial`,
  `PaperLib.Representation.virtuallyAbelian_sharpness_perm_fin_three`: sharpness and
  non-irreducibility witnesses on `Equiv.Perm (Fin 3)` and `alternatingGroup (Fin 3)`.

## References

- P. Hall, *On the finiteness of certain soluble groups*, Proc. London Math. Soc. (3) 9 (1959),
  595–622, DOI:10.1112/plms/s3-9.4.595.
- C. C. Moore, *Groups with finite dimensional irreducible representations*, Trans. Amer. Math.
  Soc. 166 (1972), 401–410, DOI:10.1090/S0002-9947-1972-0302817-8.
- D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977,
  ISBN:978-0-471-02272-5.
-/

public section

namespace PaperLib

universe u

/-! ### Left-Spanning Bridges and Scalar-Tower Compatibility -/

section LeftSpanBridges

namespace RingHom

/-- A finite subset `s : Finset A` spans a semiring `A` as a left `B`-module via `f : B →+* A`
(`f.toModule`) if and only if every `x : A` can be written as a left `B`-linear combination
`∑ a : s, f (c a) * a.1`. -/
theorem span_finset_toModule_eq_top_iff {B A : Type*} [Semiring B] [Semiring A]
    (f : B →+* A) (s : Finset A) :
    (let _ : Module B A := f.toModule; Submodule.span B (s : Set A) = ⊤) ↔
      ∀ x : A, ∃ c : s → B, x = ∑ a : s, f (c a) * a.1 := by
  let _ : Module B A := f.toModule
  refine ⟨fun h x ↦ ?_, fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩
  · have hx : x ∈ Submodule.span B (s : Set A) := h ▸ Submodule.mem_top
    obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hx
    refine ⟨fun a ↦ μ a.1, ?_⟩
    rw [← hμ, ← Finset.sum_coe_sort s]
    rfl
  · obtain ⟨c, rfl⟩ := h x
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem (Submodule.span B (s : Set A)) (c a) (Submodule.subset_span a.2)

end RingHom

namespace IsScalarTower

/-- Restricting an `A`-module `V` with compatible `k`-action along a `k`-algebra homomorphism
`f : B →ₐ[k] A` via `Module.compHom V f.toRingHom` preserves the scalar tower `IsScalarTower k B V`.
-/
theorem of_algHom_compHom {k B A V : Type*} [CommSemiring k]
    [Semiring B] [Algebra k B] [Semiring A] [Algebra k A] (f : B →ₐ[k] A)
    [AddCommMonoid V] [Module k V] [Module A V] [IsScalarTower k A V] :
    let _ : Module B V := Module.compHom V f.toRingHom
    IsScalarTower k B V := by
  let _ : Module B V := Module.compHom V f.toRingHom
  refine ⟨fun c b v ↦ ?_⟩
  change f (c • b) • v = c • (f b • v)
  rw [map_smul f, smul_assoc]

end IsScalarTower

end LeftSpanBridges

/-! ### Frobenius Coinduction Embedding Along Left-Finite Algebra Extensions -/

namespace IsSimpleModule

section CoinductionEmbedding

/-- If `s : Finset A` spans `A` as a left `B`-module along `f : B →ₐ[k] A`, then every simple left
`A`-module `V` admits a maximal proper `B`-submodule `M₀` such that `V ⧸ M₀` is a simple left
`B`-module (carrying the induced compatible `k`-module structure) and the Frobenius evaluation map
`v ↦ (a ↦ M₀.mkQ (a.1 • v))` is an injective `k`-linear map `V →ₗ[k] (s → V ⧸ M₀)`. -/
theorem exists_simple_quotient_and_injective_pi_of_left_span
    {k B A : Type*} {V : Type u} [CommSemiring k] [Ring B] [Algebra k B] [Ring A] [Algebra k A]
    (f : B →ₐ[k] A) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] {s : Finset A}
    (hs : ∀ x : A, ∃ c : s → B, x = ∑ a : s, f (c a) * a.1) :
    let _ : Module B V := Module.compHom V f.toRingHom
    have _ : IsScalarTower k B V := IsScalarTower.of_algHom_compHom f
    ∃ M₀ : Submodule B V, IsCoatom M₀ ∧ IsSimpleModule B (V ⧸ M₀) ∧
      ∃ Φ : V →ₗ[k] (s → V ⧸ M₀), Function.Injective Φ := by
  let _ : Module B A := f.toRingHom.toModule
  let _ : Module B V := Module.compHom V f.toRingHom
  have _ : IsScalarTower k B V := IsScalarTower.of_algHom_compHom f
  have _ : IsScalarTower B A V := ⟨fun b a v ↦ mul_smul (f b) a v⟩
  have hspan : Submodule.span B (s : Set A) = ⊤ :=
    (RingHom.span_finset_toModule_eq_top_iff f.toRingHom s).mpr hs
  have _ : Module.Finite B A := ⟨⟨s, hspan⟩⟩
  have _ : Module.Finite B V := Module.Finite.trans A V
  have _ : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨M₀, hM₀, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule B V)).resolve_left bot_ne_top
  have hQ : IsSimpleModule B (V ⧸ M₀) := isSimpleModule_iff_isCoatom.mpr hM₀
  let Φ : V →ₗ[k] (s → V ⧸ M₀) :=
    LinearMap.pi fun a : s ↦ (M₀.mkQ.restrictScalars k).comp (Algebra.lsmul k k V a.1)
  refine ⟨M₀, hM₀, hQ, Φ, (injective_iff_map_eq_zero Φ).mpr ?_⟩
  let K : Submodule A V :=
    { carrier := {v : V | ∀ x : A, M₀.mkQ (x • v) = 0}
      zero_mem' x := by simp
      add_mem' {v w} hv hw x := by rw [smul_add, map_add, hv x, hw x, add_zero]
      smul_mem' y {v} hv x := by
        rw [← mul_smul]
        exact hv (x * y) }
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hM₀.1
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ K := htop ▸ Submodule.mem_top
    have hv1 : M₀.mkQ ((1 : A) • v) = 0 := hv 1
    rwa [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv1
  have hK_bot : K = ⊥ := (eq_bot_or_eq_top K).resolve_right hK_ne_top
  intro v hv
  rw [← Submodule.mem_bot (R := A), ← hK_bot]
  intro x
  obtain ⟨c, rfl⟩ := hs x
  have hv' : ∀ a : s, M₀.mkQ (a.1 • v) = 0 := fun a ↦ congrFun hv a
  have hsum : (∑ a : s, f (c a) * a.1) • v = ∑ a : s, c a • (a.1 • v) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ mul_smul (f (c a)) a.1 v
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [LinearMap.map_smul, hv' a, smul_zero]

/-- If `A` is finitely generated as a left `B`-module along `f : B →ₐ[k] A` and every simple left
`B`-module (in the universe of `V`) with a compatible `k`-vector space structure is
finite-dimensional over `k`, then every simple left `A`-module `V` is finite-dimensional over `k`.
-/
theorem finiteDimensional_of_algHom_left_finite
    {k B A : Type*} {V : Type u} [Field k] [Ring B] [Algebra k B] [Ring A] [Algebra k A]
    (f : B →ₐ[k] A) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V]
    (hfin : let _ : Module B A := f.toRingHom.toModule; Module.Finite B A)
    (hB : ∀ (Q : Type u) [AddCommGroup Q] [Module k Q] [Module B Q]
      [IsScalarTower k B Q] [IsSimpleModule B Q], FiniteDimensional k Q) :
    FiniteDimensional k V := by
  let _ : Module B A := f.toRingHom.toModule
  obtain ⟨s, hs_span⟩ := hfin.fg_top
  have hs := (RingHom.span_finset_toModule_eq_top_iff f.toRingHom s).mp hs_span
  let _ : Module B V := Module.compHom V f.toRingHom
  have _ : IsScalarTower k B V := IsScalarTower.of_algHom_compHom f
  obtain ⟨M₀, -, hQ_simple, Φ, hΦ_inj⟩ :=
    exists_simple_quotient_and_injective_pi_of_left_span (V := V) f hs
  have _ : FiniteDimensional k (V ⧸ M₀) := hB (V ⧸ M₀)
  exact Module.Finite.of_injective Φ hΦ_inj

/-- If `s : Finset A` spans `A` as a left `B`-module along `f : B →ₐ[k] A` and every simple left
`B`-module `Q` (in the universe of `V`) with a compatible `k`-action is finite-dimensional over `k`
of dimension at most `m`, then any simple left `A`-module `V` is finite-dimensional over `k` with
`0 < Module.finrank k V` and `Module.finrank k V ≤ s.card * m`. -/
theorem finrank_le_card_mul_of_algHom_left_span
    {k B A : Type*} {V : Type u} [Field k] [Ring B] [Algebra k B] [Ring A] [Algebra k A]
    (f : B →ₐ[k] A) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] {s : Finset A}
    (hs : ∀ x : A, ∃ c : s → B, x = ∑ a : s, f (c a) * a.1) {m : ℕ}
    (hB : ∀ (Q : Type u) [AddCommGroup Q] [Module k Q] [Module B Q]
      [IsScalarTower k B Q] [IsSimpleModule B Q],
      FiniteDimensional k Q ∧ Module.finrank k Q ≤ m) :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ s.card * m := by
  let _ : Module B V := Module.compHom V f.toRingHom
  have _ : IsScalarTower k B V := IsScalarTower.of_algHom_compHom f
  obtain ⟨M₀, -, hQ_simple, Φ, hΦ_inj⟩ :=
    exists_simple_quotient_and_injective_pi_of_left_span (V := V) f hs
  obtain ⟨hQ_fd, hQ_le⟩ := hB (V ⧸ M₀)
  have hV_fd : FiniteDimensional k V := Module.Finite.of_injective Φ hΦ_inj
  have _ : Nontrivial V := IsSimpleModule.nontrivial A V
  refine ⟨hV_fd, Module.finrank_pos, ?_⟩
  calc
    Module.finrank k V ≤ Module.finrank k (s → V ⧸ M₀) :=
      LinearMap.finrank_le_finrank_of_injective hΦ_inj
    _ = s.card * Module.finrank k (V ⧸ M₀) := by simp [Module.finrank_pi_fintype]
    _ ≤ s.card * m := Nat.mul_le_mul_left s.card hQ_le

end CoinductionEmbedding

/-! ### Extensions Over Commutative Finite-Type Algebras -/

section CommutativeFiniteType

private theorem finiteDimensional_of_comm_finiteType_aux
    {k B : Type*} {Q : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q] [IsSimpleModule B Q] :
    FiniteDimensional k Q := by
  classical
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule B Q›
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType k (B ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite k (B ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ 𝔪)
  exact Module.Finite.equiv (e.restrictScalars k).symm

private theorem finrank_eq_one_of_comm_finiteType_of_isAlgClosed_aux
    {k B : Type*} {Q : Type u} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]
    [IsSimpleModule B Q] :
    FiniteDimensional k Q ∧ Module.finrank k Q ≤ 1 := by
  have hfd : FiniteDimensional k Q := finiteDimensional_of_comm_finiteType_aux (B := B)
  exact ⟨hfd, (IsSimpleModule.finrank_eq_one_of_isMulCommutative B Q k).le⟩

/-- If `B` is a commutative `k`-algebra of finite type over a field `k` and `A` is finitely
generated as a left `B`-module along a `k`-algebra homomorphism `f : B →ₐ[k] A` (not necessarily
landing in the center of `A`), then every simple left `A`-module `V` is finite-dimensional over
`k`. -/
theorem finiteDimensional_of_algHom_comm_finiteType
    {k B A V : Type*} [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [Ring A] [Algebra k A] (f : B →ₐ[k] A)
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V]
    (hfin : let _ : Module B A := f.toRingHom.toModule; Module.Finite B A) :
    FiniteDimensional k V :=
  finiteDimensional_of_algHom_left_finite f hfin fun _ _ _ _ _ _ ↦
    finiteDimensional_of_comm_finiteType_aux (B := B)

/-- Over an algebraically closed field `k`, if `B` is a commutative `k`-algebra of finite type and
`s : Finset A` spans `A` as a left `B`-module along `f : B →ₐ[k] A`, then every simple left
`A`-module `V` is finite-dimensional over `k` with `0 < Module.finrank k V` and
`Module.finrank k V ≤ s.card`. -/
theorem finrank_le_card_of_algHom_comm_finiteType_of_isAlgClosed
    {k B A V : Type*} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Ring A] [Algebra k A] (f : B →ₐ[k] A)
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V]
    {s : Finset A} (hs : ∀ x : A, ∃ c : s → B, x = ∑ a : s, f (c a) * a.1) :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ s.card := by
  obtain ⟨hfd, hpos, hle⟩ := finrank_le_card_mul_of_algHom_left_span (V := V) f hs (m := 1)
    fun _ _ _ _ _ _ ↦ finrank_eq_one_of_comm_finiteType_of_isAlgClosed_aux (B := B)
  exact ⟨hfd, hpos, by simpa using hle⟩

/-- Over an algebraically closed field `k`, if `B` is a commutative `k`-algebra of finite type and
`A` is free and finitely generated as a left `B`-module along `f : B →ₐ[k] A`, then every simple
left `A`-module `V` is finite-dimensional over `k` with `0 < Module.finrank k V` and
`Module.finrank k V ≤ Module.finrank B A`. -/
theorem finrank_le_finrank_of_algHom_comm_finiteType_of_isAlgClosed
    {k B A V : Type*} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Ring A] [Algebra k A] (f : B →ₐ[k] A)
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V]
    (hfree : let _ : Module B A := f.toRingHom.toModule; Module.Free B A)
    (hfin : let _ : Module B A := f.toRingHom.toModule; Module.Finite B A) :
    let _ : Module B A := f.toRingHom.toModule
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ Module.finrank B A := by
  classical
  let _ : Module B A := f.toRingHom.toModule
  have _ : Nontrivial V := IsSimpleModule.nontrivial A V
  have _ : Nontrivial A := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨1, 0, fun h10 ↦ hv (by rw [← one_smul A v, h10, zero_smul])⟩⟩
  have _ : Nontrivial B := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (by rw [← map_one f, h10, map_zero])⟩⟩
  let b := hfree.chooseBasis
  let _ : Fintype hfree.ChooseBasisIndex := Module.Free.ChooseBasisIndex.fintype B A
  let s : Finset A := Finset.univ.image b
  have hs_span : Submodule.span B (s : Set A) = ⊤ := by simp [s]
  have hs := (RingHom.span_finset_toModule_eq_top_iff f.toRingHom s).mp hs_span
  obtain ⟨hfd, hpos, hle⟩ :=
    finrank_le_card_of_algHom_comm_finiteType_of_isAlgClosed (V := V) f hs
  refine ⟨hfd, hpos, hle.trans ?_⟩
  calc
    s.card ≤ (Finset.univ : Finset hfree.ChooseBasisIndex).card := Finset.card_image_le
    _ = Fintype.card hfree.ChooseBasisIndex := Finset.card_univ
    _ = Module.finrank B A := (Module.finrank_eq_card_chooseBasisIndex B A).symm

end CommutativeFiniteType

/-! ### Group Algebras of Finite-Index Subgroups and Virtually Abelian Groups -/

section GroupAlgebras

private theorem exists_finset_left_span_card_eq_index {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ s : Finset (MonoidAlgebra k G), s.card = H.index ∧
      ∀ x : MonoidAlgebra k G, ∃ c : s → MonoidAlgebra k H,
        x = ∑ a : s, MonoidAlgebra.mapDomainAlgHom k k H.subtype (c a) * a.1 := by
  classical
  let _ : Module (MonoidAlgebra k H) (MonoidAlgebra k G) :=
    (MonoidAlgebra.mapDomainRingHom k H.subtype).toModule
  have hrange : H.subtype.range = H := H.range_subtype
  have _ : H.subtype.range.FiniteIndex := by rwa [hrange]
  let _ : Fintype (G ⧸ H.subtype.range) := Subgroup.fintypeQuotientOfFiniteIndex
  let b := TauCeti.MonoidAlgebra.basisCosets k H.subtype H.subtype_injective
  have hb_inj : Function.Injective b := by
    intro q₁ q₂ hq
    rw [TauCeti.MonoidAlgebra.basisCosets_apply, TauCeti.MonoidAlgebra.basisCosets_apply] at hq
    exact Quotient.out_injective
      (inv_injective (MonoidAlgebra.single_left_injective one_ne_zero hq))
  let s : Finset (MonoidAlgebra k G) := Finset.univ.image b
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, hrange]
  · have hspan : Submodule.span (MonoidAlgebra k H) (s : Set (MonoidAlgebra k G)) = ⊤ := by
      simp [s]
    exact (RingHom.span_finset_toModule_eq_top_iff
      (MonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom s).mp hspan

/-- If `H` is a finite-index subgroup of `G` and every simple `MonoidAlgebra k H`-module (in the
universe of `V`) with a compatible `k`-action is finite-dimensional over `k`, then every simple
`MonoidAlgebra k G`-module `V` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_subgroup_finiteIndex
    {k G : Type*} {V : Type u} [Field k] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
    [IsScalarTower k (MonoidAlgebra k G) V] [IsSimpleModule (MonoidAlgebra k G) V]
    (hH : ∀ (Q : Type u) [AddCommGroup Q] [Module k Q] [Module (MonoidAlgebra k H) Q]
      [IsScalarTower k (MonoidAlgebra k H) Q] [IsSimpleModule (MonoidAlgebra k H) Q],
      FiniteDimensional k Q) :
    FiniteDimensional k V := by
  obtain ⟨s, -, hs⟩ := exists_finset_left_span_card_eq_index (k := k) H
  let _ : Module (MonoidAlgebra k H) (MonoidAlgebra k G) :=
    (MonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toModule
  have hspan : Submodule.span (MonoidAlgebra k H) (s : Set (MonoidAlgebra k G)) = ⊤ :=
    (RingHom.span_finset_toModule_eq_top_iff
      (MonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom s).mpr hs
  exact finiteDimensional_of_algHom_left_finite (MonoidAlgebra.mapDomainAlgHom k k H.subtype)
    ⟨⟨s, hspan⟩⟩ hH

/-- If `H` is a finite-index subgroup of `G` and every simple `MonoidAlgebra k H`-module `Q` (in
the universe of `V`) with a compatible `k`-action is finite-dimensional over `k` with
`Module.finrank k Q ≤ m`, then every simple `MonoidAlgebra k G`-module `V` is finite-dimensional
over `k` with `0 < Module.finrank k V` and `Module.finrank k V ≤ H.index * m`. -/
theorem finrank_le_index_mul_of_subgroup_finiteIndex
    {k G : Type*} {V : Type u} [Field k] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
    [IsScalarTower k (MonoidAlgebra k G) V] [IsSimpleModule (MonoidAlgebra k G) V] {m : ℕ}
    (hH : ∀ (Q : Type u) [AddCommGroup Q] [Module k Q] [Module (MonoidAlgebra k H) Q]
      [IsScalarTower k (MonoidAlgebra k H) Q] [IsSimpleModule (MonoidAlgebra k H) Q],
      FiniteDimensional k Q ∧ Module.finrank k Q ≤ m) :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ H.index * m := by
  obtain ⟨s, hcard, hs⟩ := exists_finset_left_span_card_eq_index (k := k) H
  obtain ⟨hfd, hpos, hle⟩ :=
    finrank_le_card_mul_of_algHom_left_span (V := V)
      (MonoidAlgebra.mapDomainAlgHom k k H.subtype) hs hH
  exact ⟨hfd, hpos, hcard ▸ hle⟩

open scoped IsMulCommutative in
/-- **Hall–Moore theorem (module form, arbitrary ground field)**: if a group `G` admits a finitely
generated commutative subgroup `H` of finite index, then over any field `k` every simple
`MonoidAlgebra k G`-module `V` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_virtuallyAbelian
    {k G V : Type*} [Field k] [Group G] (H : Subgroup G)
    [IsMulCommutative H] [Group.FG H] [H.FiniteIndex]
    [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
    [IsScalarTower k (MonoidAlgebra k G) V] [IsSimpleModule (MonoidAlgebra k G) V] :
    FiniteDimensional k V := by
  let _ : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := IsMulCommutative.is_comm.comm }
  have _ : Monoid.FG H := Group.fg_iff_monoid_fg.mp ‹_›
  obtain ⟨s, -, hs⟩ := exists_finset_left_span_card_eq_index (k := k) H
  let _ : Module (MonoidAlgebra k H) (MonoidAlgebra k G) :=
    (MonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toModule
  have hspan : Submodule.span (MonoidAlgebra k H) (s : Set (MonoidAlgebra k G)) = ⊤ :=
    (RingHom.span_finset_toModule_eq_top_iff
      (MonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom s).mpr hs
  exact finiteDimensional_of_algHom_comm_finiteType (MonoidAlgebra.mapDomainAlgHom k k H.subtype)
    ⟨⟨s, hspan⟩⟩

open scoped IsMulCommutative in
/-- **Hall–Moore theorem (module form, algebraically closed field)**: if a group `G` admits a
finitely generated commutative subgroup `H` of finite index and `k` is an algebraically closed
field, then every simple `MonoidAlgebra k G`-module `V` is finite-dimensional over `k` with
`0 < Module.finrank k V` and `Module.finrank k V ≤ H.index`. -/
theorem finrank_le_index_of_virtuallyAbelian_of_isAlgClosed
    {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] (H : Subgroup G)
    [IsMulCommutative H] [Group.FG H] [H.FiniteIndex]
    [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
    [IsScalarTower k (MonoidAlgebra k G) V] [IsSimpleModule (MonoidAlgebra k G) V] :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ H.index := by
  let _ : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := IsMulCommutative.is_comm.comm }
  have _ : Monoid.FG H := Group.fg_iff_monoid_fg.mp ‹_›
  obtain ⟨s, hcard, hs⟩ := exists_finset_left_span_card_eq_index (k := k) H
  obtain ⟨hfd, hpos, hle⟩ :=
    finrank_le_card_of_algHom_comm_finiteType_of_isAlgClosed (V := V)
      (MonoidAlgebra.mapDomainAlgHom k k H.subtype) hs
  exact ⟨hfd, hpos, hcard ▸ hle⟩

end GroupAlgebras

end IsSimpleModule

/-! ### Representation-Theoretic Formulation and `S₃` Sharpness Witness -/

namespace Representation

section FiniteIndexAndVirtuallyAbelian

namespace IsIrreducible

/-- If `H` is a finite-index subgroup of `G` and every irreducible `k`-linear representation of `H`
(in the universe of `V`) is finite-dimensional, then every irreducible representation `ρ` of `G` on
`V` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_finiteIndex
    {k G : Type*} {V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (H : Subgroup G) [H.FiniteIndex]
    (hH : ∀ (W : Type u) [AddCommGroup W] [Module k W] (σ : Representation k H W),
      σ.IsIrreducible → FiniteDimensional k W) :
    FiniteDimensional k V := by
  have _ : IsSimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have _ : FiniteDimensional k ρ.asModule :=
    IsSimpleModule.finiteDimensional_of_subgroup_finiteIndex (k := k) (V := ρ.asModule) H
      fun Q _ _ _ _ hQ ↦
        hH Q (_root_.Representation.ofModule' (k := k) (G := H) Q)
          ((TauCeti.Representation.isIrreducible_ofModule'_iff Q).mpr hQ)
  exact Module.Finite.equiv ρ.asModuleEquiv

/-- If `H` is a finite-index subgroup of `G` and every irreducible `k`-linear representation `σ` of
`H` (in the universe of `V`) is finite-dimensional with `Module.finrank k W ≤ m`, then any
irreducible representation `ρ` of `G` on `V` is finite-dimensional over `k` with
`0 < Module.finrank k V` and `Module.finrank k V ≤ H.index * m`. -/
theorem finrank_le_index_mul_of_finiteIndex
    {k G : Type*} {V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (H : Subgroup G) [H.FiniteIndex] {m : ℕ}
    (hH : ∀ (W : Type u) [AddCommGroup W] [Module k W] (σ : Representation k H W),
      σ.IsIrreducible → FiniteDimensional k W ∧ Module.finrank k W ≤ m) :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ H.index * m := by
  have _ : IsSimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  obtain ⟨hfd_as, hpos_as, hle_as⟩ :=
    IsSimpleModule.finrank_le_index_mul_of_subgroup_finiteIndex (k := k) (V := ρ.asModule) H
      fun Q _ _ _ _ hQ ↦
        hH Q (_root_.Representation.ofModule' (k := k) (G := H) Q)
          ((TauCeti.Representation.isIrreducible_ofModule'_iff Q).mpr hQ)
  have heq : Module.finrank k ρ.asModule = Module.finrank k V :=
    LinearEquiv.finrank_eq ρ.asModuleEquiv
  exact ⟨Module.Finite.equiv ρ.asModuleEquiv, heq ▸ hpos_as, heq ▸ hle_as⟩

open scoped IsMulCommutative in
/-- **Hall–Moore theorem (representation form, arbitrary ground field)**: if `G` has a finitely
generated commutative subgroup `H` of finite index, then over any field `k` every irreducible
`k`-linear representation `ρ : Representation k G V` is finite-dimensional over `k`. -/
theorem finiteDimensional_of_virtuallyAbelian
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (H : Subgroup G)
    [IsMulCommutative H] [Group.FG H] [H.FiniteIndex] :
    FiniteDimensional k V := by
  have _ : IsSimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have _ : FiniteDimensional k ρ.asModule :=
    IsSimpleModule.finiteDimensional_of_virtuallyAbelian (V := ρ.asModule) H
  exact Module.Finite.equiv ρ.asModuleEquiv

open scoped IsMulCommutative in
/-- **Hall–Moore theorem (representation form, algebraically closed field)**: if `G` has a finitely
generated commutative subgroup `H` of finite index and `k` is an algebraically closed field, then
every irreducible `k`-linear representation `ρ : Representation k G V` is finite-dimensional over
`k` with `0 < Module.finrank k V` and `Module.finrank k V ≤ H.index`. -/
theorem finrank_le_index_of_virtuallyAbelian_of_isAlgClosed
    {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) (H : Subgroup G)
    [IsMulCommutative H] [Group.FG H] [H.FiniteIndex] :
    FiniteDimensional k V ∧ 0 < Module.finrank k V ∧ Module.finrank k V ≤ H.index := by
  have _ : IsSimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  obtain ⟨hfd_as, hpos_as, hle_as⟩ :=
    IsSimpleModule.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed
      (k := k) (V := ρ.asModule) H
  have heq : Module.finrank k ρ.asModule = Module.finrank k V :=
    LinearEquiv.finrank_eq ρ.asModuleEquiv
  exact ⟨Module.Finite.equiv ρ.asModuleEquiv, heq ▸ hpos_as, heq ▸ hle_as⟩

end IsIrreducible

end FiniteIndexAndVirtuallyAbelian

/-! ### Sharpness and Separation Witness on `Equiv.Perm (Fin 3)` and `alternatingGroup (Fin 3)` -/

section SharpnessWitness

/-- The zero-sum hyperplane `{v : Fin n → k | ∑ i, v i = 0}` inside `Fin n → k`. -/
@[expose] def zeroSumSubmodule (k : Type*) [Semiring k] (n : ℕ) : Submodule k (Fin n → k) where
  carrier := {v : Fin n → k | ∑ i : Fin n, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : Fin n, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin n, c * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

/-- Definitional description of `PaperLib.Representation.zeroSumSubmodule`. -/
theorem zeroSumSubmodule_def (k : Type*) [Semiring k] (n : ℕ) :
    zeroSumSubmodule k n =
      { carrier := {v : Fin n → k | ∑ i : Fin n, v i = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change ∑ i : Fin n, (a i + b i) = 0
          rw [Finset.sum_add_distrib, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {v} hv ↦ by
          change ∑ i : Fin n, c * v i = 0
          rw [← Finset.mul_sum, hv, mul_zero] } :=
  rfl

/-- A vector `v : Fin n → k` belongs to `PaperLib.Representation.zeroSumSubmodule k n` if and only
if its coordinates sum to zero. -/
@[simp, grind =]
theorem mem_zeroSumSubmodule_iff {k : Type*} [Semiring k] {n : ℕ} {v : Fin n → k} :
    v ∈ zeroSumSubmodule k n ↔ ∑ i : Fin n, v i = 0 :=
  Iff.rfl

private noncomputable def augEquivZeroSumAux (k : Type*) [Semiring k] (n : ℕ) :
    (TauCeti.augmentationSubrepresentation k (Equiv.Perm (Fin n)) (Fin n)).toSubmodule ≃ₗ[k]
      zeroSumSubmodule k n where
  toFun v := ⟨fun i ↦ (v : MonoidAlgebra k (Fin n)).coeff i, by
    rw [mem_zeroSumSubmodule_iff]
    have hv := TauCeti.mem_augmentationSubrepresentation_iff.mp v.2
    simpa [Finsupp.sum_fintype] using hv⟩
  invFun w := ⟨(MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.equivFunOnFinite.symm w.1), by
    rw [TauCeti.toSubmodule_augmentationSubrepresentation, LinearMap.mem_ker]
    have hw : ∑ i : Fin n, w.1 i = 0 := w.2
    simpa [Finsupp.sum_fintype] using hw⟩
  left_inv v := by
    ext i
    simp
  right_inv w := by
    ext i
    simp
  map_add' v₁ v₂ := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp

/-- Over any ring satisfying the strong rank condition, the zero-sum hyperplane in
`Fin (n + 1) → k` has rank `n`. -/
@[simp]
theorem finrank_zeroSumSubmodule_succ (k : Type*) [Ring k] [StrongRankCondition k] (n : ℕ) :
    Module.finrank k (zeroSumSubmodule k (n + 1)) = n := by
  rw [← LinearEquiv.finrank_eq (augEquivZeroSumAux k (n + 1))]
  simp [TauCeti.finrank_augmentationSubrepresentation]

private theorem zeroSumSubmodule_le_comap_funLeft (k : Type*) [Semiring k] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    zeroSumSubmodule k n ≤
      (zeroSumSubmodule k n).comap
        (((Representation.trivial k (Equiv.Perm (Fin n)) k).funLeft (Fin n)) σ) := by
  intro v hv
  rw [Submodule.mem_comap, mem_zeroSumSubmodule_iff]
  simp only [_root_.Representation.funLeft_apply, _root_.Representation.trivial_apply,
    Equiv.Perm.smul_def]
  exact (Equiv.sum_comp σ⁻¹ v).trans hv

/-- The standard reflection representation of `Equiv.Perm (Fin n)` on the zero-sum hyperplane
`PaperLib.Representation.zeroSumSubmodule k n`, acting by coordinate permutation
`(σ • v) i = v (σ⁻¹ i)`. -/
@[expose] def stdReflection (k : Type*) [Semiring k] (n : ℕ) :
    Representation k (Equiv.Perm (Fin n)) (zeroSumSubmodule k n) :=
  ((Representation.trivial k (Equiv.Perm (Fin n)) k).funLeft (Fin n)).subrepresentation
    (zeroSumSubmodule k n) fun σ v hv ↦ by
      rw [Submodule.mem_comap, mem_zeroSumSubmodule_iff]
      simp only [_root_.Representation.funLeft_apply, _root_.Representation.trivial_apply,
        Equiv.Perm.smul_def]
      exact (Equiv.sum_comp σ⁻¹ v).trans hv

/-- Definitional description of `PaperLib.Representation.stdReflection`. -/
theorem stdReflection_def (k : Type*) [Semiring k] (n : ℕ) :
    stdReflection k n =
      ((Representation.trivial k (Equiv.Perm (Fin n)) k).funLeft (Fin n)).subrepresentation
        (zeroSumSubmodule k n) fun σ v hv ↦ by
          rw [Submodule.mem_comap, mem_zeroSumSubmodule_iff]
          simp only [_root_.Representation.funLeft_apply, _root_.Representation.trivial_apply,
            Equiv.Perm.smul_def]
          exact (Equiv.sum_comp σ⁻¹ v).trans hv :=
  rfl

/-- Coordinate evaluation of `PaperLib.Representation.stdReflection`: `σ` sends `v` to
`i ↦ v (σ⁻¹ i)`. -/
@[simp, grind =]
theorem coe_stdReflection_apply {k : Type*} [Semiring k] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : zeroSumSubmodule k n) (i : Fin n) :
    (stdReflection k n σ v : Fin n → k) i = (v : Fin n → k) (σ⁻¹ i) := by
  simp [stdReflection, Equiv.Perm.smul_def]

/-- Over any field `k` with `(3 : k) ≠ 0`, the `2`-dimensional standard reflection representation
of `Equiv.Perm (Fin 3)` on `PaperLib.Representation.zeroSumSubmodule k 3` is irreducible. -/
theorem isIrreducible_stdReflection_three {k : Type*} [Field k] (h3 : (3 : k) ≠ 0) :
    (stdReflection k 3).IsIrreducible := by
  refine Representation.isIrreducible_of_linearEquiv (augEquivZeroSumAux k 3) (fun σ v ↦ ?_)
    (TauCeti.isIrreducible_standardRepresentation_fin_three h3)
  ext i
  simp [augEquivZeroSumAux, Equiv.Perm.smul_def]

/-- Over any field `k` and for every `n ≥ 2`, the natural permutation representation of
`Equiv.Perm (Fin n)` on `Fin n → k` is not irreducible, as the zero-sum hyperplane has intermediate
dimension `n - 1` strictly between `0` and `n`. -/
theorem not_isIrreducible_funLeft_trivial (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((Representation.trivial k (Equiv.Perm (Fin n)) k).funLeft (Fin n)).IsIrreducible := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro hirr
  let W : Subrepresentation
      ((Representation.trivial k (Equiv.Perm (Fin (m + 2))) k).funLeft (Fin (m + 2))) :=
    { toSubmodule := zeroSumSubmodule k (m + 2)
      apply_mem_toSubmodule σ _ hv := zeroSumSubmodule_le_comap_funLeft k (m + 2) σ hv }
  have hW_rank : Module.finrank k W.toSubmodule = m + 1 := finrank_zeroSumSubmodule_succ k (m + 1)
  rcases eq_bot_or_eq_top W with hbot | htop
  · have h0 : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    rw [h0, finrank_bot] at hW_rank
    omega
  · have h1 : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
    rw [h1, finrank_top, Module.finrank_fin_fun] at hW_rank
    omega

open scoped IsMulCommutative in
/-- **Sharpness and separation witness for virtually abelian groups on `S₃` and `A₃`**:
`alternatingGroup (Fin 3)` is a finitely generated commutative subgroup of `Equiv.Perm (Fin 3)` of
finite index `2`; over any algebraically closed field `k` of characteristic zero, the standard
reflection representation `stdReflection k 3` on `zeroSumSubmodule k 3` is irreducible of dimension
`2 = (alternatingGroup (Fin 3)).index` (attaining the Hall–Moore upper bound while violating the
central square-root bound `Module.finrank k V ^ 2 ≤ 2` since `2 < 2 ^ 2`), whereas the
`3`-dimensional permutation representation on `Fin 3 → k` is reducible. -/
theorem virtuallyAbelian_sharpness_perm_fin_three (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] :
    IsMulCommutative (alternatingGroup (Fin 3)) ∧
      Group.FG (alternatingGroup (Fin 3)) ∧
      (alternatingGroup (Fin 3)).FiniteIndex ∧
      (alternatingGroup (Fin 3)).index = 2 ∧
      (stdReflection k 3).IsIrreducible ∧
      Module.finrank k (zeroSumSubmodule k 3) = 2 ∧
      Module.finrank k (zeroSumSubmodule k 3) = (alternatingGroup (Fin 3)).index ∧
      (alternatingGroup (Fin 3)).index < Module.finrank k (zeroSumSubmodule k 3) ^ 2 ∧
      (∀ (V : Type*) [AddCommGroup V] [Module k V] (ρ : Representation k (Equiv.Perm (Fin 3)) V),
        ρ.IsIrreducible → Module.finrank k V ≤ Module.finrank k (zeroSumSubmodule k 3)) ∧
      ¬ ((Representation.trivial k (Equiv.Perm (Fin 3)) k).funLeft (Fin 3)).IsIrreducible := by
  have hcomm : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hfg : Group.FG (alternatingGroup (Fin 3)) := inferInstance
  have hfi : (alternatingGroup (Fin 3)).FiniteIndex := inferInstance
  have hidx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hirr : (stdReflection k 3).IsIrreducible :=
    isIrreducible_stdReflection_three (Nat.cast_ne_zero.mpr (by decide))
  have hdim : Module.finrank k (zeroSumSubmodule k 3) = 2 := finrank_zeroSumSubmodule_succ k 2
  have hsq : (alternatingGroup (Fin 3)).index < Module.finrank k (zeroSumSubmodule k 3) ^ 2 := by
    rw [hidx, hdim]
    decide
  refine ⟨hcomm, hfg, hfi, hidx, hirr, hdim, hdim.trans hidx.symm, hsq, ?_,
    not_isIrreducible_funLeft_trivial k (by decide)⟩
  intro V _ _ ρ hρ
  obtain ⟨-, -, hle⟩ :=
    IsIrreducible.finrank_le_index_of_virtuallyAbelian_of_isAlgClosed hρ (alternatingGroup (Fin 3))
  omega

end SharpnessWitness

end Representation

end PaperLib
