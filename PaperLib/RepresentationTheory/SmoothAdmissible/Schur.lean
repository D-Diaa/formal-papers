module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Tensor.External

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Smooth Schur's Lemmas, Central Characters, and External Tensor Products

This module develops admissible Schur's lemma, Dixmier's cardinal Schur lemma, Jacquet's
second-countable smooth Schur lemma, scalar-commutant central characters, and external tensor
products of smooth, admissible, and irreducible representations.

Over an algebraically closed field `k`, scalar-commutant rigidity (`ρ.IsOfRealType`) holds either
by admissibility (via eigenvalues on `V^K` for compact open `K`, automatic on locally compact
nonarchimedean groups) or by Jacquet–Dixmier's cardinal bound (on second-countable groups over
uncountable `k`, without admissibility). Central elements act via `ρ.centralChar hbij`, and
`ρ₁.externalTensor ρ₂` preserves smoothness, admissibility (via `(V₁ ⊗ V₂)^{K₁ × K₂}` in
characteristic zero), and irreducibility without finite-dimensionality when `ρ₁` is of real type.

## Main declarations

* `Representation.exists_compact_openSubgroup_nontrivial_invariants`,
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_invariants`,
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible`,
  `Representation.IsIrreducible.isOfRealType_of_isAdmissible`: admissible Schur's lemma.
* `OpenSubgroup.countable_quotient`, `Representation.IsSmooth.rank_le_aleph0_of_span_orbit_eq_top`,
  `Representation.IsIrreducible.rank_le_aleph0_of_isSmooth`: second-countable coset countability
  and countable-rank bounds.
* `DivisionRing.bijective_algebraMap_of_lift_rank_lt_card`,
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt`,
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable`,
  `Representation.IsIrreducible.isOfRealType_of_uncountable`: Dixmier and Jacquet Schur lemmas.
* `Representation.centerIntertwiningMap`, `Representation.centralChar`,
  `Representation.IsOfRealType.centralChar`, `Representation.centralChar_charTwist_apply`,
  `Representation.IsSmooth.isOpen_ker_centralChar`, `Representation.smoothDual_center_apply`,
  `Representation.centralChar_smoothDual`: central characters and contragredient inversion.
* `Representation.IsSmooth.externalTensor`, `Representation.IsSmooth.tprod`,
  `Representation.externalTensorOpenInvariantsEquiv`, `Representation.IsAdmissible.externalTensor`,
  `Representation.IsIrreducible.externalTensor`,
  `Representation.IsIrreducible.externalTensor_of_isAdmissible`: external tensor products.
* `Representation.exists_nontrivial_centralChar_ne_one`,
  `Representation.exists_nontrivial_centralChar_eq_one`: `[Nontrivial]` witnesses over `ℚ`.
-/

public section

open Polynomial
open scoped Cardinal MonoidAlgebra TensorProduct Topology

namespace Representation

section ScalarCommutantField

variable {k M V : Type*} [Field k] [Monoid M] [AddCommGroup V] [Module k V]

private theorem bijective_algebraMap_intertwiningMap_iff_bijective_endSubalgebra
    (ρ : Representation k M V) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) ↔
      Function.Bijective (algebraMap k ρ.endSubalgebra) := by
  have hcomm : (ρ.intertwiningAlgEquivEndSubalgebra : IntertwiningMap ρ ρ → ρ.endSubalgebra) ∘
      algebraMap k (IntertwiningMap ρ ρ) = algebraMap k ρ.endSubalgebra :=
    funext ρ.intertwiningAlgEquivEndSubalgebra.commutes
  exact hcomm ▸ (ρ.intertwiningAlgEquivEndSubalgebra.bijective.of_comp_iff' _).symm

/-- Over a field `k`, `algebraMap k (IntertwiningMap ρ ρ)` is bijective if and only if `ρ` is of
real type (`ρ.IsOfRealType`). -/
theorem bijective_algebraMap_intertwiningMap_iff_isOfRealType (ρ : Representation k M V) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) ↔ ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_bijective_endSubalgebra ρ).trans
    (isOfRealType_iff_bijective_algebraMap ρ).symm

/-- Over a field `k`, when `V` is nontrivial, surjectivity of `algebraMap k (IntertwiningMap ρ ρ)`
implies bijectivity. -/
theorem bijective_algebraMap_intertwiningMap_of_surjective (ρ : Representation k M V)
    [Nontrivial V] (hsurj : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have hcomm : (ρ.intertwiningAlgEquivEndSubalgebra : IntertwiningMap ρ ρ → ρ.endSubalgebra) ∘
      algebraMap k (IntertwiningMap ρ ρ) = algebraMap k ρ.endSubalgebra :=
    funext ρ.intertwiningAlgEquivEndSubalgebra.commutes
  exact (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr
    ((isOfRealType_iff ρ).mpr
      ⟨‹Nontrivial V›, hcomm ▸ ρ.intertwiningAlgEquivEndSubalgebra.surjective.comp hsurj⟩)

end ScalarCommutantField

/-! ### Admissible Schur's lemma -/

section AdmissibleSchur

/-- On a locally compact nonarchimedean group `G`, every smooth representation `ρ` on a nontrivial
`k`-module `V` admits a compact open subgroup `K` whose `K`-invariant submodule is nontrivial. -/
theorem exists_compact_openSubgroup_nontrivial_invariants
    {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [LocallyCompactSpace G] [AddCommGroup V] [Module k V] [Nontrivial V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      Nontrivial (invariants (ρ.comp K.toSubgroup.subtype)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨K, hK, hvK⟩ := (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ v).mp
    (mem_smoothSubmodule_iff.mpr (isSmooth_iff.mp hρ v))
  exact ⟨K, hK, ⟨⟨0, ⟨v, hvK⟩, fun h0 ↦ hv (congrArg Subtype.val h0).symm⟩⟩⟩

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- **Admissible Schur's lemma (with explicit compact-open invariants witness)**: over an
algebraically closed field `k`, if `ρ` is an irreducible admissible representation of a topological
group `G` and `K` is a compact open subgroup with nontrivial `K`-invariants, then the scalar map
`algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_invariants
    {ρ : Representation k G V} [hρ : ρ.IsIrreducible] (hadm : ρ.IsAdmissible)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    [Nontrivial (invariants (ρ.comp K.toSubgroup.subtype))] :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have : Nontrivial V := hρ.nontrivial
  refine bijective_algebraMap_intertwiningMap_of_surjective ρ fun T ↦ ?_
  have : FiniteDimensional k (invariants (ρ.comp K.toSubgroup.subtype)) :=
    hadm.finite_invariants K hK
  let TK : Module.End k (invariants (ρ.comp K.toSubgroup.subtype)) :=
    (T.res K.toSubgroup.subtype).invariantsMap
  obtain ⟨c, hc⟩ := TK.exists_eigenvalue
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hw_ne : (w : V) ≠ 0 := fun h0 ↦ hw.2 (Subtype.ext h0)
  have hTw : T w.1 = c • w.1 := by
    simpa only [TK, IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res,
      SetLike.val_smul] using congrArg Subtype.val hw.apply_eq_smul
  let S : IntertwiningMap ρ ρ := T - algebraMap k (IntertwiningMap ρ ρ) c
  have hSw : (w : V) ∈ S.ker := by
    change S w.1 = 0
    rw [IntertwiningMap.coe_sub, Pi.sub_apply, hTw, IntertwiningMap.algebraMap_apply,
      IntertwiningMap.smul_apply, IntertwiningMap.coe_one, id_eq, sub_self]
  have hker_ne : S.ker ≠ ⊥ := by intro hbot; rw [hbot] at hSw; exact hw_ne hSw
  have hker_top : S.ker = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S.ker).resolve_left hker_ne
  refine ⟨c, (sub_eq_zero.mp (IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))).symm⟩
  have hv : v ∈ S.ker := hker_top ▸ Submodule.mem_top
  exact hv

/-- **Admissible Schur's lemma (`IsOfRealType` form with explicit invariants witness)**: over an
algebraically closed field `k`, an irreducible admissible representation admitting a compact open
subgroup with nontrivial invariants is of real type. -/
theorem IsIrreducible.isOfRealType_of_invariants
    {ρ : Representation k G V} [ρ.IsIrreducible] (hadm : ρ.IsAdmissible)
    {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    [Nontrivial (invariants (ρ.comp K.toSubgroup.subtype))] : ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_invariants hadm hK)

/-- **Admissible Schur's lemma on locally compact nonarchimedean groups**: over an algebraically
closed field `k`, for every irreducible admissible representation `ρ` of a locally compact
nonarchimedean group `G`, `algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    {ρ : Representation k G V} [hρ : ρ.IsIrreducible] (hadm : ρ.IsAdmissible) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨K, hK, _⟩ := exists_compact_openSubgroup_nontrivial_invariants hadm.isSmooth
  exact IsIrreducible.algebraMap_intertwiningMap_bijective_of_invariants hadm hK

/-- **Admissible Schur's lemma on locally compact nonarchimedean groups (`IsOfRealType` form)**:
over an algebraically closed field `k`, every irreducible admissible representation of a locally
compact nonarchimedean group is of real type. -/
theorem IsIrreducible.isOfRealType_of_isAdmissible
    [NonarchimedeanGroup G] [LocallyCompactSpace G]
    {ρ : Representation k G V} [ρ.IsIrreducible] (hadm : ρ.IsAdmissible) : ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible hadm)

end AdmissibleSchur

end Representation

/-! ### Second-countable coset countability and smooth rank bound -/

/-- In a second-countable topological group `G`, the left coset space `G ⧸ U.toSubgroup` of any
open subgroup `U` is countable. -/
theorem OpenSubgroup.countable_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [SecondCountableTopology G] (U : OpenSubgroup G) :
    Countable (G ⧸ U.toSubgroup) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

namespace Representation

section CountableSmoothRank

variable {F G V : Type*} [Field F] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [SecondCountableTopology G] [AddCommGroup V] [Module F V]

/-- On a second-countable topological group `G`, any smooth representation `ρ` over a field `F`
whose `G`-orbit of a single vector `v₀` spans `V` over `F` has `F`-rank at most `ℵ₀`. -/
theorem IsSmooth.rank_le_aleph0_of_span_orbit_eq_top {ρ : Representation F G V} (hρ : ρ.IsSmooth)
    {v₀ : V} (hspan : Submodule.span F (Set.range fun g : G ↦ ρ g v₀) = ⊤) :
    Module.rank F V ≤ ℵ₀ := by
  obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ v₀
  have : Countable (G ⧸ U.toSubgroup) := U.countable_quotient
  have hrange : (Set.range fun g : G ↦ ρ g v₀) ⊆
      Set.range fun q : G ⧸ U.toSubgroup ↦ ρ (Quotient.out q) v₀ := by
    rintro _ ⟨g, rfl⟩
    refine ⟨(g : G ⧸ U.toSubgroup), ?_⟩
    have hu : (Quotient.out (g : G ⧸ U.toSubgroup))⁻¹ * g ∈ U :=
      QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ U.toSubgroup))
    change ρ (Quotient.out (g : G ⧸ U.toSubgroup)) v₀ = ρ g v₀
    rw [← hU _ hu, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left, hU _ hu]
  have htop : Submodule.span F (Set.range fun q : G ⧸ U.toSubgroup ↦ ρ (Quotient.out q) v₀) = ⊤ :=
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono hrange)
  rw [← rank_top F V, ← htop]
  exact (rank_span_le _).trans (Set.countable_range _).le_aleph0

/-- On a second-countable topological group `G`, every irreducible smooth representation `ρ` over
any field `F` has `F`-rank at most `ℵ₀`. -/
theorem IsIrreducible.rank_le_aleph0_of_isSmooth {ρ : Representation F G V} [hρ : ρ.IsIrreducible]
    (hsmooth : ρ.IsSmooth) : Module.rank F V ≤ ℵ₀ := by
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine hsmooth.rank_le_aleph0_of_span_orbit_eq_top (v₀ := v₀) ?_
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span F (Set.range fun g : G ↦ ρ g v₀)
      apply_mem_toSubmodule g := by
        have hle : Submodule.span F (Set.range fun x : G ↦ ρ x v₀) ≤
            (Submodule.span F (Set.range fun x : G ↦ ρ x v₀)).comap (ρ g) := by
          rw [Submodule.span_le]
          rintro _ ⟨x, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_comap, ← mul_apply_eq_comp, ← map_mul]
          exact Submodule.subset_span ⟨g * x, rfl⟩
        exact fun v hv ↦ hle hv }
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hv₀ <| by
    have hv₀_mem : v₀ ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv₀_mem
  exact congrArg Subrepresentation.toSubmodule
    ((IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne)

end CountableSmoothRank

end Representation

/-! ### Dixmier's cardinal Schur lemma and Jacquet's smooth Schur lemma -/

section DixmierDivisionRing

universe u v
variable {k : Type u} {D : Type v} [Field k] [IsAlgClosed k] [DivisionRing D] [Algebra k D]

private lemma aeval_ne_zero_of_notMem_range {T : D}
    (hT : T ∉ Set.range (algebraMap k D)) {Q : k[X]} (hQ : Q ≠ 0) : aeval T Q ≠ 0 := by
  intro hQT
  rw [(IsAlgClosed.splits Q).eq_prod_roots] at hQT
  have hlead : algebraMap k D Q.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero (algebraMap k D)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  rw [map_mul, aeval_C, mul_eq_zero, or_iff_right hlead] at hQT
  obtain ⟨L, hL⟩ := Quotient.exists_rep Q.roots
  rw [← hL, Multiset.quot_mk_to_coe, Multiset.map_coe, Multiset.prod_coe, map_list_prod] at hQT
  obtain ⟨p, hp, hp0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hQT)
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at hp0
  exact hT ⟨r, hp0.symm⟩

private lemma linearIndependent_inv_sub_algebraMap {T : D}
    (hT : T ∉ Set.range (algebraMap k D)) :
    LinearIndependent k (fun c : k ↦ (T - algebraMap k D c)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hne (c : k) : T - algebraMap k D c ≠ 0 := sub_ne_zero.mpr fun h ↦ hT ⟨c, h.symm⟩
  let Q : k[X] := ∑ a ∈ s, C (g a) * ∏ b ∈ s.erase a, (X - C b)
  have hQeval : aeval i Q ≠ 0 := by
    simp only [Q, map_sum, map_mul, map_prod, map_sub, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [Finset.sum_eq_single i]
    · exact mul_ne_zero hgi (Finset.prod_ne_zero_iff.mpr fun b hb ↦
        sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
    · intro a _ hai
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, hi⟩) (sub_self i), mul_zero]
    · exact fun hni ↦ (hni hi).elim
  have hQne : Q ≠ 0 := fun h0 ↦ hQeval (by simp [h0])
  let P_all : k[X] := ∏ b ∈ s, (X - C b)
  have hterm (a : k) (ha : a ∈ s) :
      (T - algebraMap k D a)⁻¹ * aeval T P_all = aeval T (∏ b ∈ s.erase a, (X - C b)) := by
    have hP : P_all = (X - C a) * ∏ b ∈ s.erase a, (X - C b) :=
      (Finset.mul_prod_erase s (fun b ↦ X - C b) ha).symm
    rw [hP, map_mul, aeval_sub, aeval_X, aeval_C, inv_mul_cancel_left₀ (hne a)]
  have hQT : aeval T Q = 0 :=
    calc
      aeval T Q = ∑ a ∈ s, g a • aeval T (∏ b ∈ s.erase a, (X - C b)) := by
        simp only [Q, map_sum, map_mul, aeval_C, Algebra.smul_def]
      _ = ∑ a ∈ s, g a • ((T - algebraMap k D a)⁻¹ * aeval T P_all) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [hterm a ha]
      _ = (∑ a ∈ s, g a • (T - algebraMap k D a)⁻¹) * aeval T P_all := by
        simp only [smul_mul_assoc, Finset.sum_mul]
      _ = 0 := by rw [hsum, zero_mul]
  exact aeval_ne_zero_of_notMem_range hT hQne hQT

/-- **Dixmier's lemma for division algebras (universe-polymorphic form)**: over an algebraically
closed field `k`, if `D` is a division `k`-algebra whose `k`-vector space rank satisfies
`Cardinal.lift (Module.rank k D) < Cardinal.lift #k`, then `algebraMap k D` is bijective. -/
theorem DivisionRing.bijective_algebraMap_of_lift_rank_lt_card
    (h : Cardinal.lift.{u} (Module.rank k D) < Cardinal.lift.{v} #k) :
    Function.Bijective (algebraMap k D) := by
  refine ⟨(algebraMap k D).injective, fun T ↦ ?_⟩
  by_contra hT
  exact not_le_of_gt h (linearIndependent_inv_sub_algebraMap hT).cardinal_lift_le_rank

/-- **Dixmier's lemma for division algebras (same-universe form)**: over an algebraically closed
field `k`, if `D` is a division `k`-algebra in the same universe with `Module.rank k D < #k`, then
`algebraMap k D` is bijective. -/
theorem DivisionRing.bijective_algebraMap_of_rank_lt_card {D' : Type u} [DivisionRing D']
    [Algebra k D'] (h : Module.rank k D' < #k) : Function.Bijective (algebraMap k D') :=
  DivisionRing.bijective_algebraMap_of_lift_rank_lt_card (by simpa using h)

end DixmierDivisionRing

namespace Representation

section DixmierAndJacquetSchur

universe u v w

/-- **Dixmier's cardinal Schur lemma (universe-polymorphic form)**: over an algebraically closed
field `k`, if `ρ` is an irreducible representation of a monoid `M` whose `k`-rank satisfies
`Cardinal.lift (Module.rank k V) < Cardinal.lift #k`, then `algebraMap k (IntertwiningMap ρ ρ)` is
bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt
    {k : Type u} {M : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Monoid M]
    [AddCommGroup V] [Module k V] {ρ : Representation k M V} [hρ : ρ.IsIrreducible]
    (hrank : Cardinal.lift.{u} (Module.rank k V) < Cardinal.lift.{w} #k) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  classical
  have : IsSimpleModule k[M] ρ.asModule := inferInstance
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let ev : IntertwiningMap ρ ρ →ₗ[k] V :=
    { toFun f := f v₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hev : Function.Injective ev := fun f₁ f₂ h ↦ by
    by_contra hne
    have hbij := (IsIrreducible.bijective_or_eq_zero (f₁ - f₂)).resolve_right (sub_ne_zero.mpr hne)
    exact hv₀ (hbij.1 ((sub_eq_zero.mpr h).trans (map_zero _).symm))
  have hle : Module.rank k (Module.End k[M] ρ.asModule) ≤ Module.rank k V :=
    (IntertwiningMap.equivAlgEnd (ρ := ρ)).symm.toLinearEquiv.rank_eq.trans_le
      (ev.rank_le_of_injective hev)
  have hbij_end : Function.Bijective (algebraMap k (Module.End k[M] ρ.asModule)) :=
    DivisionRing.bijective_algebraMap_of_lift_rank_lt_card
      ((Cardinal.lift_le.mpr hle).trans_lt hrank)
  have hcomm :
      (IntertwiningMap.equivAlgEnd (ρ := ρ) : IntertwiningMap ρ ρ → Module.End k[M] ρ.asModule) ∘
        algebraMap k (IntertwiningMap ρ ρ) = algebraMap k (Module.End k[M] ρ.asModule) :=
    funext (IntertwiningMap.equivAlgEnd (ρ := ρ)).commutes
  exact ((IntertwiningMap.equivAlgEnd (ρ := ρ)).bijective.of_comp_iff' _).mp (hcomm ▸ hbij_end)

/-- **Dixmier's cardinal Schur lemma (`IsOfRealType`, universe-polymorphic form)**: over an
algebraically closed field `k`, every irreducible representation `ρ` of a monoid `M` satisfying
`Cardinal.lift (Module.rank k V) < Cardinal.lift #k` is of real type. -/
theorem IsIrreducible.isOfRealType_of_lift_rank_lt
    {k : Type u} {M : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Monoid M]
    [AddCommGroup V] [Module k V] {ρ : Representation k M V} [ρ.IsIrreducible]
    (hrank : Cardinal.lift.{u} (Module.rank k V) < Cardinal.lift.{w} #k) : ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt hrank)

/-- **Dixmier's cardinal Schur lemma (same-universe form)**: over an algebraically closed field
`k`, if `ρ` is an irreducible representation of a monoid `M` on `V` in the same universe with
`Module.rank k V < #k`, then `algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_rank_lt
    {k : Type u} {M : Type v} {V : Type u} [Field k] [IsAlgClosed k] [Monoid M]
    [AddCommGroup V] [Module k V] {ρ : Representation k M V} [ρ.IsIrreducible]
    (hrank : Module.rank k V < #k) : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) :=
  IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt (by simpa using hrank)

/-- **Dixmier's cardinal Schur lemma (`IsOfRealType`, same-universe form)**: over an algebraically
closed field `k`, every irreducible representation `ρ` in the same universe with
`Module.rank k V < #k` is of real type. -/
theorem IsIrreducible.isOfRealType_of_rank_lt
    {k : Type u} {M : Type v} {V : Type u} [Field k] [IsAlgClosed k] [Monoid M]
    [AddCommGroup V] [Module k V] {ρ : Representation k M V} [ρ.IsIrreducible]
    (hrank : Module.rank k V < #k) : ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_rank_lt hrank)

/-- **Jacquet's smooth Schur lemma**: on a second-countable topological group `G`, over an
uncountable algebraically closed field `k`, `algebraMap k (IntertwiningMap ρ ρ)` is bijective for
every irreducible smooth representation `ρ` (without assuming admissibility). -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable
    {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Uncountable k]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [SecondCountableTopology G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]
    (hsmooth : ρ.IsSmooth) : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have hle : Cardinal.lift.{u} (Module.rank k V) ≤ ℵ₀ := by
    simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_le.{u}.mpr (IsIrreducible.rank_le_aleph0_of_isSmooth hsmooth)
  have hlt : (ℵ₀ : Cardinal.{max w u}) < Cardinal.lift.{w} #k := by
    rw [← Cardinal.lift_aleph0.{w, u}, Cardinal.lift_lt]
    exact Cardinal.aleph0_lt_mk (α := k)
  exact IsIrreducible.algebraMap_intertwiningMap_bijective_of_lift_rank_lt (hle.trans_lt hlt)

/-- **Jacquet's smooth Schur lemma (`IsOfRealType` form)**: on a second-countable topological
group `G`, over an uncountable algebraically closed field `k`, every irreducible smooth
representation `ρ` is of real type (without assuming admissibility). -/
theorem IsIrreducible.isOfRealType_of_uncountable
    {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Uncountable k]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [SecondCountableTopology G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]
    (hsmooth : ρ.IsSmooth) : ρ.IsOfRealType :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable hsmooth)

end DixmierAndJacquetSchur

/-! ### Scalar-commutant central characters -/

section CentralCharCommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The `G`-equivariant endomorphism `ρ (z : G)` attached to a central element
`z : Subgroup.center G`. -/
@[expose] def centerIntertwiningMap (ρ : Representation k G V) (z : Subgroup.center G) :
    IntertwiningMap ρ ρ :=
  IntertwiningMap.centralMul ρ (z : G)
    (Submonoid.mem_center_iff.mpr (Subgroup.mem_center_iff.mp z.2))

/-- The underlying linear map of `ρ.centerIntertwiningMap z` is `ρ (z : G)`. -/
theorem centerIntertwiningMap_def (ρ : Representation k G V) (z : Subgroup.center G) :
    (ρ.centerIntertwiningMap z).toLinearMap = ρ (z : G) := rfl

/-- Pointwise evaluation of `ρ.centerIntertwiningMap z` on a vector `v : V`. -/
@[simp, grind =]
theorem centerIntertwiningMap_apply (ρ : Representation k G V) (z : Subgroup.center G) (v : V) :
    ρ.centerIntertwiningMap z v = ρ (z : G) v := rfl

/-- The identity element of `Subgroup.center G` acts as the identity intertwining map. -/
@[simp]
theorem centerIntertwiningMap_one (ρ : Representation k G V) : ρ.centerIntertwiningMap 1 = 1 := by
  ext v; simp

/-- `ρ.centerIntertwiningMap` is multiplicative on `Subgroup.center G`. -/
@[simp]
theorem centerIntertwiningMap_mul (ρ : Representation k G V) (z₁ z₂ : Subgroup.center G) :
    ρ.centerIntertwiningMap (z₁ * z₂) =
      ρ.centerIntertwiningMap z₁ * ρ.centerIntertwiningMap z₂ := by
  ext v; simp [mul_apply_eq_comp]

private def centerIntertwiningMonoidHom (ρ : Representation k G V) :
    Subgroup.center G →* IntertwiningMap ρ ρ where
  toFun := ρ.centerIntertwiningMap
  map_one' := ρ.centerIntertwiningMap_one
  map_mul' := ρ.centerIntertwiningMap_mul

/-- The **central character** `ω_ρ : Subgroup.center G →* kˣ` of a `k`-linear representation `ρ`
for which `algebraMap k (IntertwiningMap ρ ρ)` is bijective, sending each central element `z` to
the unique unit `ω_ρ(z) ∈ kˣ` by which `ρ (z : G)` acts on `V`. -/
noncomputable def centralChar (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) : Subgroup.center G →* kˣ :=
  let e := AlgEquiv.ofBijective (Algebra.ofId k (IntertwiningMap ρ ρ)) hbij
  (Units.map e.symm.toRingHom.toMonoidHom).comp
    (MonoidHom.toHomUnits ρ.centerIntertwiningMonoidHom)

/-- Characterizing equation of `ρ.centralChar hbij`: the scalar endomorphism associated to
`ρ.centralChar hbij z` equals `ρ.centerIntertwiningMap z`. -/
theorem centralChar_def (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) (z : Subgroup.center G) :
    algebraMap k (IntertwiningMap ρ ρ) (ρ.centralChar hbij z : k) = ρ.centerIntertwiningMap z :=
  (AlgEquiv.ofBijective (Algebra.ofId k (IntertwiningMap ρ ρ)) hbij).apply_symm_apply
    (ρ.centerIntertwiningMap z)

/-- Every central element `z : Subgroup.center G` acts on `V` as scalar multiplication by
`ρ.centralChar hbij z`. -/
@[simp, grind =]
theorem centralChar_smul (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (z : Subgroup.center G) (v : V) : (ρ.centralChar hbij z : k) • v = ρ (z : G) v := by
  simpa only [IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
    IntertwiningMap.coe_one, id_eq, centerIntertwiningMap_apply] using
    DFunLike.congr_fun (ρ.centralChar_def hbij z) v

/-- Pointwise evaluation of `ρ (z : G)` in terms of `ρ.centralChar hbij z`. -/
theorem apply_center_eq_centralChar_smul (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (z : Subgroup.center G) (v : V) : ρ (z : G) v = (ρ.centralChar hbij z : k) • v :=
  (ρ.centralChar_smul hbij z v).symm

end CentralCharCommRing

section CentralCharField

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Convenience wrapper constructing the central character `Subgroup.center G →* kˣ` directly from
`hρ : ρ.IsOfRealType` over a field `k`. -/
noncomputable def IsOfRealType.centralChar {ρ : Representation k G V} (hρ : ρ.IsOfRealType) :
    Subgroup.center G →* kˣ :=
  ρ.centralChar ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr hρ)

/-- Unfolding `hρ.centralChar` in terms of `Representation.centralChar`. -/
theorem IsOfRealType.centralChar_def {ρ : Representation k G V} (hρ : ρ.IsOfRealType) :
    hρ.centralChar =
      ρ.centralChar ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr hρ) := (rfl)

/-- Every central element `z : Subgroup.center G` acts on a real-type representation `ρ` as scalar
multiplication by `hρ.centralChar z`. -/
@[simp, grind =]
theorem IsOfRealType.centralChar_smul {ρ : Representation k G V} (hρ : ρ.IsOfRealType)
    (z : Subgroup.center G) (v : V) : (hρ.centralChar z : k) • v = ρ (z : G) v :=
  ρ.centralChar_smul _ z v

/-- Over a field `k`, at any nonzero vector `v₀ ≠ 0`, `ρ.centralChar hbij z` is the unique scalar
`c : k` satisfying `ρ (z : G) v₀ = c • v₀`. -/
theorem centralChar_eq_iff_apply_eq_smul {ρ : Representation k G V}
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    {z : Subgroup.center G} {c : k} {v₀ : V} (hv₀ : v₀ ≠ 0) :
    (ρ.centralChar hbij z : k) = c ↔ ρ (z : G) v₀ = c • v₀ := by
  refine ⟨fun hc ↦ hc ▸ ρ.apply_center_eq_centralChar_smul hbij z v₀, fun h ↦ ?_⟩
  have hsub : ((ρ.centralChar hbij z : k) - c) • v₀ = 0 := by
    rw [sub_smul, ρ.centralChar_smul hbij z v₀, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)

/-- Transport of bijectivity of `algebraMap k (IntertwiningMap · ·)` along a representation
equivalence `e : ρ.Equiv σ`. -/
theorem Equiv.bijective_algebraMap_intertwiningMap {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    Function.Bijective (algebraMap k (IntertwiningMap σ σ)) :=
  (bijective_algebraMap_intertwiningMap_iff_isOfRealType σ).mpr
    ((e.isOfRealType_iff).mp ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp hbij))

/-- Equivalent representations over a field `k` have identical central characters. -/
theorem Equiv.centralChar_eq {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    σ.centralChar (e.bijective_algebraMap_intertwiningMap hbij) = ρ.centralChar hbij := by
  have : Nontrivial V :=
    ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp hbij).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hev₀ : e v₀ ≠ 0 := fun h0 ↦ hv₀ (e.injective (h0.trans (map_zero e).symm))
  ext z
  refine (centralChar_eq_iff_apply_eq_smul _ hev₀).mpr ?_
  have he := IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap (z : G) v₀
  simp only [Equiv.coe_toIntertwiningMap] at he
  rw [← he, ρ.apply_center_eq_centralChar_smul hbij z v₀, map_smul]

/-- Twisting a representation `ρ` by a linear character `χ : G →* kˣ` preserves equivariant
endomorphisms and therefore preserves bijectivity of `algebraMap k (IntertwiningMap · ·)`. -/
theorem bijective_algebraMap_intertwiningMap_charTwist_iff (χ : G →* kˣ)
    (ρ : Representation k G V) :
    Function.Bijective (algebraMap k (IntertwiningMap (ρ.charTwist χ) (ρ.charTwist χ))) ↔
      Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  let equivTwist : IntertwiningMap (ρ.charTwist χ) (ρ.charTwist χ) ≃ₐ[k] IntertwiningMap ρ ρ :=
    { toFun f :=
        { toLinearMap := f.toLinearMap
          isIntertwining' g := LinearMap.ext fun v ↦ by
            have hf := IntertwiningMap.isIntertwining (ρ.charTwist χ) (ρ.charTwist χ) f g v
            rw [charTwist_apply_apply, charTwist_apply_apply, map_smul] at hf
            have hunit := congrArg (fun x : V ↦ ((χ g)⁻¹ : kˣ) • x) hf
            simp only [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val,
              inv_mul_cancel₀ (Units.ne_zero (χ g)), one_smul] at hunit
            exact hunit }
      invFun f :=
        { toLinearMap := f.toLinearMap
          isIntertwining' g := LinearMap.ext fun v ↦ by
            simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
              charTwist_apply_apply, map_smul]
            rw [IntertwiningMap.isIntertwining ρ ρ f g v] }
      left_inv _ := rfl, right_inv _ := rfl
      map_mul' _ _ := rfl, map_add' _ _ := rfl, commutes' _ := rfl }
  have hcomm :
      (equivTwist : IntertwiningMap (ρ.charTwist χ) (ρ.charTwist χ) → IntertwiningMap ρ ρ) ∘
        algebraMap k (IntertwiningMap (ρ.charTwist χ) (ρ.charTwist χ)) =
      algebraMap k (IntertwiningMap ρ ρ) := funext equivTwist.commutes
  exact hcomm ▸ (equivTwist.bijective.of_comp_iff' _).symm

/-- Twisting `ρ` by a linear character `χ : G →* kˣ` multiplies the central character by the
restriction of `χ` to `Subgroup.center G`. -/
@[simp, grind =]
theorem centralChar_charTwist_apply (χ : G →* kˣ) {ρ : Representation k G V}
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) (z : Subgroup.center G) :
    (ρ.charTwist χ).centralChar
        ((bijective_algebraMap_intertwiningMap_charTwist_iff χ ρ).mpr hbij) z =
      χ (z : G) * ρ.centralChar hbij z := by
  have : Nontrivial V :=
    ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp hbij).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine Units.ext ((centralChar_eq_iff_apply_eq_smul _ hv₀).mpr ?_)
  rw [charTwist_apply_apply, ρ.apply_center_eq_centralChar_smul hbij z v₀, smul_smul,
    Units.val_mul]

section SmoothCentralChar

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- When `ρ` is smooth over a field `k`, the kernel of its central character `ρ.centralChar hbij`
is an open subgroup of `Subgroup.center G` in the subspace topology. -/
theorem IsSmooth.isOpen_ker_centralChar {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    IsOpen ((ρ.centralChar hbij).ker : Set (Subgroup.center G)) := by
  have : Nontrivial V :=
    ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mp hbij).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ v₀
  let UZ := U.comap (Subgroup.center G).subtype continuous_subtype_val
  refine (ρ.centralChar hbij).ker.isOpen_of_openSubgroup (U := UZ) fun z hz ↦ ?_
  exact MonoidHom.mem_ker.mpr (Units.ext ((centralChar_eq_iff_apply_eq_smul hbij hv₀).mpr
    (by rw [Units.val_one, one_smul]; exact hU (z : G) hz)))

/-- When `ρ` is smooth over a field `k`, the one-dimensional representation
`ofLinearCharacter (ρ.centralChar hbij)` of `Subgroup.center G` is smooth. -/
theorem IsSmooth.isSmooth_ofLinearCharacter_centralChar {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    (ofLinearCharacter (ρ.centralChar hbij)).IsSmooth :=
  isSmooth_iff.mpr fun _ ↦
    ⟨⟨(ρ.centralChar hbij).ker, hρ.isOpen_ker_centralChar hbij⟩, fun z hz ↦ by
      have hz1 : ρ.centralChar hbij z = 1 := hz
      simp [hz1]⟩

/-- On the smooth contragredient `ρ.smoothDual`, every central element `z : Subgroup.center G` acts
by `(ρ.centralChar hbij z)⁻¹`. -/
@[simp, grind =]
theorem smoothDual_center_apply (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (z : Subgroup.center G) (φ : ρ.dual.smoothSubmodule) :
    ρ.smoothDual (z : G) φ = ((ρ.centralChar hbij z)⁻¹ : kˣ) • φ := by
  refine Subtype.ext (LinearMap.ext fun v ↦ ?_)
  have hz_inv : (z⁻¹ : Subgroup.center G).1 = (z : G)⁻¹ := rfl
  change (φ : Module.Dual k V) (ρ (z : G)⁻¹ v) = (((ρ.centralChar hbij z)⁻¹ : kˣ) : k) • φ.1 v
  rw [← hz_inv, ρ.apply_center_eq_centralChar_smul hbij z⁻¹ v, map_smul, map_inv]

/-- When `algebraMap k (IntertwiningMap ρ.smoothDual ρ.smoothDual)` is also bijective, the central
character of `ρ.smoothDual` is the inverse `(ρ.centralChar hbij)⁻¹`. -/
@[simp, grind =]
theorem centralChar_smoothDual (ρ : Representation k G V)
    (hbij : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (hdual : Function.Bijective
      (algebraMap k (IntertwiningMap (V := ρ.dual.smoothSubmodule) ρ.smoothDual ρ.smoothDual))) :
    centralChar (V := ρ.dual.smoothSubmodule) ρ.smoothDual hdual = (ρ.centralChar hbij)⁻¹ := by
  have : Nontrivial ρ.dual.smoothSubmodule :=
    ((bijective_algebraMap_intertwiningMap_iff_isOfRealType (V := ρ.dual.smoothSubmodule)
      ρ.smoothDual).mp hdual).nontrivial
  obtain ⟨φ₀, hφ₀⟩ := exists_ne (0 : ρ.dual.smoothSubmodule)
  ext z
  refine (centralChar_eq_iff_apply_eq_smul (V := ρ.dual.smoothSubmodule) hdual hφ₀).mpr ?_
  change ⇑(ρ.smoothDual (z : G)) φ₀ = (((ρ.centralChar hbij z)⁻¹ : kˣ) : k) • φ₀
  exact ρ.smoothDual_center_apply hbij z φ₀

end SmoothCentralChar

end CentralCharField

/-! ### External tensor products of smooth, admissible, and irreducible representations -/

section ExternalTensorAPI

variable {k M₁ M₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid M₁] [Monoid M₂]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- Characterization of `Representation.externalTensor` as the internal tensor product of the two
coordinate pullbacks. -/
theorem externalTensor_def (ρ₁ : Representation k M₁ V₁) (ρ₂ : Representation k M₂ V₂) :
    ρ₁.externalTensor ρ₂ =
      tprod (ρ₁.comp (MonoidHom.fst M₁ M₂)) (ρ₂.comp (MonoidHom.snd M₁ M₂)) := by
  ext p : 1; exact _root_.TensorProduct.ext' fun _ _ ↦ by simp

/-- Symmetry form of `Representation.externalTensor_comp_diag` expressing the internal tensor
product `ρ₁.tprod ρ₂` as the diagonal restriction of `ρ₁.externalTensor ρ₂`. -/
theorem tprod_eq_externalTensor_comp_diag {M : Type*} [Monoid M]
    (ρ₁ : Representation k M V₁) (ρ₂ : Representation k M V₂) :
    ρ₁.tprod ρ₂ = (ρ₁.externalTensor ρ₂).comp ((MonoidHom.id M).prod (MonoidHom.id M)) :=
  (ρ₁.externalTensor_comp_diag ρ₂).symm

end ExternalTensorAPI

section ExternalTensorSmooth

variable {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k]
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]

/-- If `ρ₁` and `ρ₂` are smooth representations over a commutative semiring `k`, then their
external tensor product `ρ₁.externalTensor ρ₂` is a smooth representation of `G₁ × G₂`. -/
theorem IsSmooth.externalTensor {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) : (ρ₁.externalTensor ρ₂).IsSmooth := by
  rw [isSmooth_iff_smoothSubmodule_eq_top, eq_top_iff, ← _root_.TensorProduct.span_tmul_eq_top,
    Submodule.span_le]
  rintro _ ⟨v₁, v₂, rfl⟩
  obtain ⟨U₁, hU₁⟩ := isSmooth_iff.mp hρ₁ v₁
  obtain ⟨U₂, hU₂⟩ := isSmooth_iff.mp hρ₂ v₂
  exact mem_smoothSubmodule_iff.mpr ⟨U₁.prod U₂, fun g hg ↦ by
    rw [externalTensor_apply_tmul, hU₁ g.1 hg.1, hU₂ g.2 hg.2]⟩

/-- If `ρ₁` and `ρ₂` are smooth representations of a topological group `G` over a commutative
semiring `k`, then their internal tensor product `ρ₁.tprod ρ₂` is smooth. -/
theorem IsSmooth.tprod {G : Type*} [Group G] [TopologicalSpace G]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) : (ρ₁.tprod ρ₂).IsSmooth :=
  isSmooth_iff.mpr fun z ↦ by
    obtain ⟨U, hU⟩ := isSmooth_iff.mp (hρ₁.externalTensor hρ₂) z
    refine ⟨U.comap ((MonoidHom.id G).prod (MonoidHom.id G))
      (continuous_id.prodMk continuous_id), fun g hg ↦ ?_⟩
    rw [tprod_eq_externalTensor_comp_diag]; exact hU (g, g) hg

end ExternalTensorSmooth

section ExternalTensorAdmissible

variable {k G₁ G₂ V₁ V₂ : Type*} [Field k] [CharZero k]
  [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

section TopologicalGroup

variable [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]

omit [CharZero k] in
private theorem exists_open_normal_fixing_finset {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {ι : Type*} [Finite ι] (v : ι → V) :
    ∃ N : Subgroup K.toSubgroup, N.Normal ∧ IsOpen (N : Set K.toSubgroup) ∧
      ∀ i, v i ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) := by
  have hex (i : ι) : ∃ N : Subgroup K.toSubgroup,
      N.Normal ∧ IsOpen (N : Set K.toSubgroup) ∧
        v i ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) := by
    obtain ⟨U, hU⟩ := isSmooth_iff.mp hρ (v i)
    let H := U.toSubgroup.subgroupOf K.toSubgroup
    exact ⟨H.normalCore, inferInstance,
      isOpen_normalCore_of_isOpen_subgroup hK H (K.toSubgroup.subgroupOf_isOpen _ U.isOpen),
      fun n ↦ hU n.1.1 (H.normalCore_le n.2)⟩
  choose Nf hNn hNo hNfix using hex
  refine ⟨⨅ i, Nf i, Subgroup.normal_iInf_normal hNn, ?_,
    fun i n ↦ hNfix i ⟨n.1, Subgroup.mem_iInf.mp n.2 i⟩⟩
  rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hNo

private theorem smoothAverage_tensorProduct_map_eq_self
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂)) {z : V₁ ⊗[k] V₂}
    (hz : z ∈ invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype)) :
    _root_.TensorProduct.map (smoothAverage ρ₁ hρ₁ K₁ hK₁) (smoothAverage ρ₂ hρ₂ K₂ hK₂) z = z := by
  classical
  obtain ⟨S, rfl⟩ := _root_.TensorProduct.exists_finset z
  obtain ⟨N₁, _, hN₁o, hp₁⟩ := exists_open_normal_fixing_finset hρ₁ K₁ hK₁ (fun p : S ↦ p.1.1)
  obtain ⟨N₂, _, hN₂o, hp₂⟩ := exists_open_normal_fixing_finset hρ₂ K₂ hK₂ (fun p : S ↦ p.1.2)
  have : N₁.FiniteIndex := finiteIndex_of_isOpen_subgroup hK₁ N₁ hN₁o
  have : N₂.FiniteIndex := finiteIndex_of_isOpen_subgroup hK₂ N₂ hN₂o
  let _ : Fintype (K₁.toSubgroup ⧸ N₁) := Fintype.ofFinite _
  let _ : Fintype (K₂.toSubgroup ⧸ N₂) := Fintype.ofFinite _
  have hrep₁ (p : S) (q : K₁.toSubgroup ⧸ N₁) :
      ((quotientToInvariants (ρ₁.comp K₁.toSubgroup.subtype) N₁ q ⟨p.1.1, hp₁ p⟩ :
        invariants ((ρ₁.comp K₁.toSubgroup.subtype).comp N₁.subtype)) : V₁) =
      ρ₁ (Quotient.out q : K₁.toSubgroup).1 p.1.1 := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hrep₂ (p : S) (q : K₂.toSubgroup ⧸ N₂) :
      ((quotientToInvariants (ρ₂.comp K₂.toSubgroup.subtype) N₂ q ⟨p.1.2, hp₂ p⟩ :
        invariants ((ρ₂.comp K₂.toSubgroup.subtype).comp N₂.subtype)) : V₂) =
      ρ₂ (Quotient.out q : K₂.toSubgroup).1 p.1.2 := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hterm (p : S) :
      _root_.TensorProduct.map (smoothAverage ρ₁ hρ₁ K₁ hK₁) (smoothAverage ρ₂ hρ₂ K₂ hK₂)
          (p.1.1 ⊗ₜ[k] p.1.2) =
        (Fintype.card (K₁.toSubgroup ⧸ N₁) : k)⁻¹ • (Fintype.card (K₂.toSubgroup ⧸ N₂) : k)⁻¹ •
          ∑ q₁ : K₁.toSubgroup ⧸ N₁, ∑ q₂ : K₂.toSubgroup ⧸ N₂,
            (ρ₁.externalTensor ρ₂)
              ((Quotient.out q₁ : K₁.toSubgroup).1, (Quotient.out q₂ : K₂.toSubgroup).1)
              (p.1.1 ⊗ₜ[k] p.1.2) := by
    rw [_root_.TensorProduct.map_tmul,
      smoothAverage_eq_of_fintype_quotient ρ₁ hρ₁ K₁ hK₁ N₁ (hp₁ p),
      smoothAverage_eq_of_fintype_quotient ρ₂ hρ₂ K₂ hK₂ N₂ (hp₂ p)]
    simp_rw [hrep₁ p, hrep₂ p]
    rw [_root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul,
      _root_.TensorProduct.tmul_smul]
    congr 2; rw [_root_.TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [_root_.TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun q₂ _ ↦ by rw [externalTensor_apply_tmul]
  rw [map_sum, ← S.sum_coe_sort]; simp_rw [hterm]
  rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_comm]
  have hinner (q₁ : K₁.toSubgroup ⧸ N₁) :
      (∑ x : S, ∑ q₂ : K₂.toSubgroup ⧸ N₂,
        (ρ₁.externalTensor ρ₂)
          ((Quotient.out q₁ : K₁.toSubgroup).1, (Quotient.out q₂ : K₂.toSubgroup).1)
          (x.1.1 ⊗ₜ[k] x.1.2)) = ∑ _ : K₂.toSubgroup ⧸ N₂, ∑ p ∈ S, p.1 ⊗ₜ[k] p.2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [← map_sum, S.sum_coe_sort (fun p ↦ p.1 ⊗ₜ[k] p.2)]
    exact hz ⟨((Quotient.out q₁ : K₁.toSubgroup).1, (Quotient.out q₂ : K₂.toSubgroup).1),
      (Quotient.out q₁ : K₁.toSubgroup).2, (Quotient.out q₂ : K₂.toSubgroup).2⟩
  simp_rw [hinner]
  have hne₁ : (Fintype.card (K₁.toSubgroup ⧸ N₁) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne₂ : (Fintype.card (K₂.toSubgroup ⧸ N₂) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  rw [smul_comm (Fintype.card (K₁.toSubgroup ⧸ N₁) : k),
    smul_smul (Fintype.card (K₂.toSubgroup ⧸ N₂) : k)⁻¹, inv_mul_cancel₀ hne₂, one_smul,
    smul_smul (Fintype.card (K₁.toSubgroup ⧸ N₁) : k)⁻¹, inv_mul_cancel₀ hne₁, one_smul]

/-- Canonical `k`-linear isomorphism `V₁^{K₁} ⊗[k] V₂^{K₂} ≃ₗ[k] (V₁ ⊗[k] V₂)^{K₁ × K₂}` for smooth
representations `ρ₁, ρ₂` over a field of characteristic zero and compact open subgroups `K₁, K₂`,
with inverse induced by `TensorProduct.map (smoothAverage ρ₁ ...) (smoothAverage ρ₂ ...)`. -/
noncomputable def externalTensorOpenInvariantsEquiv
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂)) :
    invariants (ρ₁.comp K₁.toSubgroup.subtype) ⊗[k]
        invariants (ρ₂.comp K₂.toSubgroup.subtype) ≃ₗ[k]
      invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype) :=
  let sub₁ := invariants (ρ₁.comp K₁.toSubgroup.subtype)
  let sub₂ := invariants (ρ₂.comp K₂.toSubgroup.subtype)
  let subProd := invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype)
  let fwd := (_root_.TensorProduct.map sub₁.subtype sub₂.subtype).codRestrict subProd fun x ↦ by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul u₁ u₂ =>
      intro g
      change (ρ₁.externalTensor ρ₂) g.1 (u₁.1 ⊗ₜ[k] u₂.1) = u₁.1 ⊗ₜ[k] u₂.1
      have hu₁ : ρ₁ g.1.1 u₁.1 = u₁.1 := u₁.2 ⟨g.1.1, g.2.1⟩
      have hu₂ : ρ₂ g.1.2 u₂.1 = u₂.1 := u₂.2 ⟨g.1.2, g.2.2⟩
      rw [externalTensor_apply_tmul, hu₁, hu₂]
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  let p₁ := (smoothAverage ρ₁ hρ₁ K₁ hK₁).codRestrict _ (smoothAverage_mem_invariants ρ₁ hρ₁ K₁ hK₁)
  let p₂ := (smoothAverage ρ₂ hρ₂ K₂ hK₂).codRestrict _ (smoothAverage_mem_invariants ρ₂ hρ₂ K₂ hK₂)
  LinearEquiv.ofLinearMap fwd ((_root_.TensorProduct.map p₁ p₂).comp subProd.subtype)
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      have hcomp : (subProd.subtype.comp fwd).comp (_root_.TensorProduct.map p₁ p₂) =
        _root_.TensorProduct.map (smoothAverage ρ₁ hρ₁ K₁ hK₁) (smoothAverage ρ₂ hρ₂ K₂ hK₂) := by
        ext v₁ v₂; rfl
      change ((subProd.subtype.comp fwd).comp (_root_.TensorProduct.map p₁ p₂)) z.1 = z.1
      rw [hcomp]; exact smoothAverage_tensorProduct_map_eq_self hρ₁ hρ₂ K₁ hK₁ K₂ hK₂ z.2)
    (_root_.TensorProduct.ext' fun u₁ u₂ ↦ by
      have hu₁ : p₁ u₁.1 = u₁ := Subtype.ext (smoothAverage_eq_self_of_mem ρ₁ hρ₁ K₁ hK₁ u₁.2)
      have hu₂ : p₂ u₂.1 = u₂ := Subtype.ext (smoothAverage_eq_self_of_mem ρ₂ hρ₂ K₂ hK₂ u₂.2)
      change p₁ u₁.1 ⊗ₜ[k] p₂ u₂.1 = u₁ ⊗ₜ[k] u₂
      rw [hu₁, hu₂])

/-- Unfolding `externalTensorOpenInvariantsEquiv` as the tensor product of invariant submodule
inclusions. -/
theorem externalTensorOpenInvariantsEquiv_def {ρ₁ : Representation k G₁ V₁}
    {ρ₂ : Representation k G₂ V₂} (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂))
    (x : invariants (ρ₁.comp K₁.toSubgroup.subtype) ⊗[k]
      invariants (ρ₂.comp K₂.toSubgroup.subtype)) :
    (externalTensorOpenInvariantsEquiv hρ₁ hρ₂ K₁ hK₁ K₂ hK₂ x : V₁ ⊗[k] V₂) =
      _root_.TensorProduct.map (invariants (ρ₁.comp K₁.toSubgroup.subtype)).subtype
        (invariants (ρ₂.comp K₂.toSubgroup.subtype)).subtype x := (rfl)

/-- Action of `externalTensorOpenInvariantsEquiv` on a pure tensor `u₁ ⊗ₜ[k] u₂`. -/
@[simp, grind =]
theorem coe_externalTensorOpenInvariantsEquiv_tmul {ρ₁ : Representation k G₁ V₁}
    {ρ₂ : Representation k G₂ V₂} (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂))
    (u₁ : invariants (ρ₁.comp K₁.toSubgroup.subtype))
    (u₂ : invariants (ρ₂.comp K₂.toSubgroup.subtype)) :
    (externalTensorOpenInvariantsEquiv hρ₁ hρ₂ K₁ hK₁ K₂ hK₂ (u₁ ⊗ₜ[k] u₂) : V₁ ⊗[k] V₂) =
      (u₁ : V₁) ⊗ₜ[k] (u₂ : V₂) := (rfl)

/-- Formula for the inverse `(externalTensorOpenInvariantsEquiv ...).symm` via the tensor product
of smooth averaging projections. -/
@[simp, grind =]
theorem externalTensorOpenInvariantsEquiv_symm_apply {ρ₁ : Representation k G₁ V₁}
    {ρ₂ : Representation k G₂ V₂} (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (K₁ : OpenSubgroup G₁) (hK₁ : IsCompact (K₁ : Set G₁))
    (K₂ : OpenSubgroup G₂) (hK₂ : IsCompact (K₂ : Set G₂))
    (z : invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype)) :
    (externalTensorOpenInvariantsEquiv hρ₁ hρ₂ K₁ hK₁ K₂ hK₂).symm z =
      _root_.TensorProduct.map
        ((smoothAverage ρ₁ hρ₁ K₁ hK₁).codRestrict _ (smoothAverage_mem_invariants ρ₁ hρ₁ K₁ hK₁))
        ((smoothAverage ρ₂ hρ₂ K₂ hK₂).codRestrict _ (smoothAverage_mem_invariants ρ₂ hρ₂ K₂ hK₂))
        z.1 := (rfl)

end TopologicalGroup

/-- Over a field of characteristic zero, if `G₁` and `G₂` are locally compact nonarchimedean
topological groups and `ρ₁, ρ₂` are admissible, then `ρ₁.externalTensor ρ₂` is admissible. -/
theorem IsAdmissible.externalTensor
    [NonarchimedeanGroup G₁] [LocallyCompactSpace G₁]
    [NonarchimedeanGroup G₂] [LocallyCompactSpace G₂]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsAdmissible) (hρ₂ : ρ₂.IsAdmissible) :
    (ρ₁.externalTensor ρ₂).IsAdmissible := by
  rw [isAdmissible_iff]
  refine ⟨hρ₁.isSmooth.externalTensor hρ₂.isSmooth, fun K _ ↦ ?_⟩
  obtain ⟨U₁, U₂, hU₁o, hU₂o, h11, h21, hsub⟩ :=
    isOpen_prod_iff.mp K.isOpen (1 : G₁) (1 : G₂) K.one_mem
  obtain ⟨K₁, hK₁c, hK₁sub⟩ := exists_compact_openSubgroup_subset (hU₁o.mem_nhds h11)
  obtain ⟨K₂, hK₂c, hK₂sub⟩ := exists_compact_openSubgroup_subset (hU₂o.mem_nhds h21)
  have hinc : invariants ((ρ₁.externalTensor ρ₂).comp K.toSubgroup.subtype) ≤
      invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype) :=
    fun _ hz g ↦ hz ⟨g.1, hsub ⟨hK₁sub g.2.1, hK₂sub g.2.2⟩⟩
  have : Module.Finite k (invariants (ρ₁.comp K₁.toSubgroup.subtype)) :=
    hρ₁.finite_invariants K₁ hK₁c
  have : Module.Finite k (invariants (ρ₂.comp K₂.toSubgroup.subtype)) :=
    hρ₂.finite_invariants K₂ hK₂c
  have : Module.Finite k
      (invariants ((ρ₁.externalTensor ρ₂).comp (K₁.toSubgroup.prod K₂.toSubgroup).subtype)) :=
    Module.Finite.equiv
      (externalTensorOpenInvariantsEquiv hρ₁.isSmooth hρ₂.isSmooth K₁ hK₁c K₂ hK₂c)
  exact Module.Finite.of_injective (Submodule.inclusion hinc) (Submodule.inclusion_injective hinc)

end ExternalTensorAdmissible

section ExternalTensorIrreducible

variable {k M₁ M₂ V₁ V₂ : Type*} [Field k] [Monoid M₁] [Monoid M₂]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

private theorem exists_ne_zero_forall_tmul_mem_of_surjective_algebraMap
    (ρ₁ : Representation k M₁ V₁) [ρ₁.IsIrreducible]
    (hsurj : Function.Surjective (algebraMap k (IntertwiningMap ρ₁ ρ₁)))
    {P : Submodule k (V₁ ⊗[k] V₂)} (hP : ∀ m₁ : M₁, ∀ z ∈ P, (ρ₁ m₁).rTensor V₂ z ∈ P)
    {z : V₁ ⊗[k] V₂} (hzP : z ∈ P) (hz : z ≠ 0) :
    ∃ w : V₂, w ≠ 0 ∧ ∀ v : V₁, v ⊗ₜ[k] w ∈ P := by
  classical
  let b := Module.Free.chooseBasis k V₁
  let e := _root_.TensorProduct.equivFinsuppOfBasisLeft b (N := V₂)
  have hez : e z ≠ 0 := fun h0 ↦ hz (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨i₀, hi₀⟩ : (e z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hez
  have hsum : z = ∑ i : (e z).support, b i.1 ⊗ₜ[k] e z i.1 := by
    conv_lhs => rw [← e.symm_apply_apply z]
    rw [_root_.TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum,
      ← (e z).support.sum_coe_sort]
  have hli_k := b.linearIndependent.comp (fun i : (e z).support ↦ i.1) Subtype.val_injective
  have hli_D : LinearIndependent (Module.End k[M₁] ρ₁.asModule)
      (fun i : (e z).support ↦ ρ₁.asModuleEquiv.symm (b i.1)) := by
    rw [Fintype.linearIndependent_iff] at hli_k ⊢
    intro g hg i
    have hscal (j : (e z).support) : ∃ c : k, ∀ x : ρ₁.asModule, g j x = c • x := by
      let f_int : IntertwiningMap ρ₁ ρ₁ := (IntertwiningMap.equivAlgEnd (ρ := ρ₁)).symm (g j)
      obtain ⟨c, hc⟩ := hsurj f_int
      refine ⟨c, fun x ↦ ?_⟩
      change f_int (ρ₁.asModuleEquiv x) = c • x
      rw [← hc, IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
        IntertwiningMap.coe_one, id_eq]; rfl
    choose c hc using hscal
    have hgk : ∑ j : (e z).support, c j • b j.1 = 0 :=
      ρ₁.asModuleEquiv.symm.injective <| by
        rw [map_zero, map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
        rw [LinearEquiv.map_smul, ← hc j]; rfl
    ext x; rw [hc i x, hli_k c hgk i, zero_smul, LinearMap.zero_apply]
  have : IsSimpleModule k[M₁] ρ₁.asModule := inferInstance
  refine ⟨e z i₀, Finsupp.mem_support_iff.mp hi₀, fun v ↦ ?_⟩
  let idx₀ : (e z).support := ⟨i₀, hi₀⟩
  obtain ⟨r, hr⟩ := hli_D.exists_smul_eq
    (fun j : (e z).support ↦ if j = idx₀ then ρ₁.asModuleEquiv.symm v else 0)
  have hr_act : ∀ r' : k[M₁], (ρ₁.asAlgebraHom r').rTensor V₂ z ∈ P := fun r' ↦ by
    induction r' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha₁ ha₂ =>
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]; exact P.add_mem ha₁ ha₂
    | single m₁ c =>
      rw [asAlgebraHom_single, LinearMap.rTensor_smul, LinearMap.smul_apply]
      exact P.smul_mem c (hP m₁ z hzP)
  have himg : (ρ₁.asAlgebraHom r).rTensor V₂ z = v ⊗ₜ[k] e z i₀ := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    have hterm (j : (e z).support) : (ρ₁.asAlgebraHom r).rTensor V₂ (b j.1 ⊗ₜ[k] e z j.1) =
        if j = idx₀ then v ⊗ₜ[k] e z i₀ else 0 := by
      rw [LinearMap.rTensor_tmul]
      have hj := congrArg ρ₁.asModuleEquiv (hr j)
      rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] at hj; rw [hj]
      by_cases hji : j = idx₀
      · subst hji; simp only [↓reduceIte, LinearEquiv.apply_symm_apply, idx₀]
      · simp only [hji, ↓reduceIte, map_zero, _root_.TensorProduct.zero_tmul]
    simp_rw [hterm]; simp
  exact himg ▸ hr_act r

/-- **Dimension-free irreducibility of external tensor products**: for arbitrary monoids `M₁, M₂`
and any field `k`, if `ρ₁` and `ρ₂` are irreducible representations and
`algebraMap k (IntertwiningMap ρ₁ ρ₁)` is surjective, then `ρ₁.externalTensor ρ₂` is irreducible. -/
theorem IsIrreducible.externalTensor
    {ρ₁ : Representation k M₁ V₁} {ρ₂ : Representation k M₂ V₂}
    (hρ₁ : ρ₁.IsIrreducible) (hρ₂ : ρ₂.IsIrreducible)
    (hsurj : Function.Surjective (algebraMap k (IntertwiningMap ρ₁ ρ₁))) :
    (ρ₁.externalTensor ρ₂).IsIrreducible := by
  let _ := hρ₁
  have := hρ₁.nontrivial
  have := hρ₂.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V₁)
  have : Nontrivial (V₁ ⊗[k] V₂) :=
    _root_.TensorProduct.nontrivial_of_linearMap_injective_of_flat_right k V₁ V₂
      (LinearMap.toSpanSingleton k V₁ v₀) (smul_left_injective k hv₀)
  refine ⟨fun N ↦ (eq_or_ne N ⊥).imp_right fun hN ↦ ?_⟩
  obtain ⟨z, hzN, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h : N.toSubmodule = ⊥ ↦
    hN (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  obtain ⟨w₀, hw₀, hwN⟩ := exists_ne_zero_forall_tmul_mem_of_surjective_algebraMap ρ₁ hsurj
    (fun m₁ x hx ↦ by
      have hm := N.apply_mem_toSubmodule (m₁, 1) hx
      rwa [externalTensor_apply, map_one, Module.End.one_eq_id, ← LinearMap.rTensor_def] at hm)
    hzN hz
  let M : Subrepresentation ρ₂ :=
    { toSubmodule :=
        { carrier := {w | ∀ v : V₁, v ⊗ₜ[k] w ∈ N.toSubmodule}
          add_mem' ha hb v := by
            simpa only [_root_.TensorProduct.tmul_add] using N.toSubmodule.add_mem (ha v) (hb v)
          zero_mem' v := by simp
          smul_mem' c _ hw v := by
            simpa only [_root_.TensorProduct.tmul_smul] using N.toSubmodule.smul_mem c (hw v) }
      apply_mem_toSubmodule m₂ _ hw v := by
        simpa only [externalTensor_apply_tmul, map_one, one_apply_eq_self] using
          N.apply_mem_toSubmodule (1, m₂) (hw v) }
  have hwM : w₀ ∈ M.toSubmodule := hwN
  have hM : M = ⊤ := (hρ₂.eq_bot_or_eq_top M).resolve_left fun h ↦ hw₀ <| by
    simpa only [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] using hwM
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr ?_)
  rw [← _root_.TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨v, w, rfl⟩
  have hw : w ∈ M.toSubmodule := by
    rw [hM, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
  exact hw v

/-- **Dimension-free irreducibility of external tensor products (`IsOfRealType` form)**: over any
field `k`, if `ρ₁` is irreducible of real type and `ρ₂` is irreducible, then `ρ₁.externalTensor ρ₂`
is irreducible. -/
theorem IsIrreducible.externalTensor_of_isOfRealType
    {ρ₁ : Representation k M₁ V₁} {ρ₂ : Representation k M₂ V₂}
    (hρ₁ : ρ₁.IsIrreducible) (hρ₂ : ρ₂.IsIrreducible) (hreal : ρ₁.IsOfRealType) :
    (ρ₁.externalTensor ρ₂).IsIrreducible :=
  hρ₁.externalTensor hρ₂
    ((bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ₁).mpr hreal).surjective

/-- Over an algebraically closed field `k`, if `G₁` is a locally compact nonarchimedean group,
`ρ₁` is an irreducible admissible representation of `G₁`, and `ρ₂` is any irreducible
representation of a monoid `M₂`, then `ρ₁.externalTensor ρ₂` is irreducible. -/
theorem IsIrreducible.externalTensor_of_isAdmissible [IsAlgClosed k]
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [NonarchimedeanGroup G₁] [LocallyCompactSpace G₁]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k M₂ V₂}
    [hρ₁ : ρ₁.IsIrreducible] (hadm : ρ₁.IsAdmissible) (hρ₂ : ρ₂.IsIrreducible) :
    (ρ₁.externalTensor ρ₂).IsIrreducible :=
  hρ₁.externalTensor_of_isOfRealType hρ₂ (IsIrreducible.isOfRealType_of_isAdmissible hadm)

end ExternalTensorIrreducible

/-! ### Domain-authentic non-vacuity witnesses for central characters -/

section NonVacuityWitnesses

private def intParityChar : Multiplicative ℤ →* ℚˣ where
  toFun g := (-1 : ℚˣ) ^ Multiplicative.toAdd g
  map_one' := zpow_zero (-1 : ℚˣ)
  map_mul' a b := zpow_add (-1 : ℚˣ) (Multiplicative.toAdd a) (Multiplicative.toAdd b)

/-- Positive non-vacuity witness for `centralChar`: on the nontrivial group `Multiplicative ℤ`, the
parity character representation over `ℚ` has bijective scalar commutant map and nontrivial central
character (`centralChar ≠ 1`). -/
theorem exists_nontrivial_centralChar_ne_one :
    ∃ (G V : Type) (_ : Group G) (_ : Nontrivial G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial V) (ρ : Representation ℚ G V)
      (hbij : Function.Bijective (algebraMap ℚ (IntertwiningMap ρ ρ))),
      ρ.centralChar hbij ≠ 1 := by
  let ρ := ofLinearCharacter intParityChar
  have hbij : Function.Bijective (algebraMap ℚ (IntertwiningMap ρ ρ)) :=
    (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr
      (isOfRealType_of_finrank_eq_one ρ (Module.finrank_self ℚ))
  refine ⟨Multiplicative ℤ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, hbij, fun h1 ↦ ?_⟩
  let z : Subgroup.center (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  have hz_act := ρ.apply_center_eq_centralChar_smul hbij z (1 : ℚ)
  rw [h1, MonoidHom.one_apply, Units.val_one, one_smul] at hz_act
  simp only [ρ, z, ofLinearCharacter_apply, mul_one] at hz_act
  have hval : (intParityChar (Multiplicative.ofAdd (1 : ℤ)) : ℚ) = -1 := by
    change (((-1 : ℚˣ) ^ (1 : ℤ) : ℚˣ) : ℚ) = -1; simp
  rw [hval] at hz_act
  norm_num at hz_act

/-- Complementary non-vacuity witness for `centralChar`: on the nontrivial group
`Multiplicative (ZMod 2)`, the one-dimensional trivial representation over `ℚ` has bijective scalar
commutant map and trivial central character (`centralChar = 1`). -/
theorem exists_nontrivial_centralChar_eq_one :
    ∃ (G V : Type) (_ : Group G) (_ : Nontrivial G) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Nontrivial V) (ρ : Representation ℚ G V)
      (hbij : Function.Bijective (algebraMap ℚ (IntertwiningMap ρ ρ))),
      ρ.centralChar hbij = 1 := by
  let ρ := trivial ℚ (Multiplicative (ZMod 2)) ℚ
  have hbij : Function.Bijective (algebraMap ℚ (IntertwiningMap ρ ρ)) :=
    (bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr
      (isOfRealType_of_finrank_eq_one ρ (Module.finrank_self ℚ))
  refine ⟨Multiplicative (ZMod 2), ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, hbij, ?_⟩
  ext z
  exact (centralChar_eq_iff_apply_eq_smul hbij one_ne_zero).mpr (by simp [ρ])

end NonVacuityWitnesses

end Representation
