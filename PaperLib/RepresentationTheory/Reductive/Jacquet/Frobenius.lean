module

public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging

/-!
# Exactness of the Jacquet Functor, Frobenius Reciprocity, and Admissibility

This module develops the core structural theorems for normalized Jacquet restriction and smooth
parabolic induction:

* **Compact-open vanishing and exactness**: in characteristic zero, when the unipotent radical
  `unipotentRad P π` is exhausted by a directed family of compact open subgroups, membership in
  `jacquetSubmodule P π ρ` is characterized by vanishing of some compact-open average
  (`Representation.mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero`), implying that the
  Jacquet functor preserves injections and exact sequences of smooth representations
  (`Representation.IntertwiningMap.jacquetMap_injective`,
  `Representation.IntertwiningMap.jacquetMap_exact`).
* **Normalized Frobenius reciprocity and supercuspidal orthogonality**: evaluation at `1 : G`
  yields a `k`-linear isomorphism `Hom_G(V, Ind_{P, δ}^{sm}(σ)) ≃ₗ[k] Hom_M(r_{P, δ}(V), W)`
  (`Representation.smoothParabolicFrobeniusEquiv`), characterizing supercuspidality along single
  parabolic projections and indexed families by vanishing of intertwining maps into parabolically
  induced representations (`Representation.IsSupercuspidalAlong.intertwiningMap_eq_zero`,
  `Representation.isSupercuspidalAlong_iff_intertwiningMap_eq_zero`,
  `Representation.isSupercuspidalFamily_iff_intertwiningMap_eq_zero`).
* **Admissibility of parabolic induction**: under a closed parabolic subgroup `P ≤ G`, a
  continuous open Levi projection, an open character kernel, and an Iwasawa decomposition
  `G = P K₀`, smooth parabolic induction preserves admissibility over any field
  (`Representation.IsAdmissible.smoothParabolicInd`).

## Main declarations

* `Representation.mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero`: compact-open averaging
  vanishing characterization of `V(N)` when `N` is exhausted by a directed family of compact open
  subgroups in characteristic zero.
* `Representation.IntertwiningMap.jacquetMap_injective`,
  `Representation.IntertwiningMap.jacquetMap_exact`: exactness of the Jacquet functor on smooth
  representations in characteristic zero.
* `Representation.smoothParabolicFrobeniusEquiv`,
  `Representation.IsSupercuspidalAlong.intertwiningMap_eq_zero`,
  `Representation.isSupercuspidalAlong_iff_intertwiningMap_eq_zero`,
  `Representation.isSupercuspidalFamily_iff_intertwiningMap_eq_zero`: normalized Frobenius
  reciprocity and orthogonality characterizations of supercuspidality.
* `Representation.IsAdmissible.smoothParabolicInd`: preservation of admissibility under smooth
  parabolic induction in the presence of an Iwasawa decomposition.
-/

public section

namespace Representation

/-! ### Compact-open vanishing criterion and exactness of the Jacquet functor -/

section JacquetExactness

variable {k G M V V₁ V₂ V₃ : Type*} [Field k] [CharZero k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]

/-- When the unipotent radical `N = unipotentRad P π` is exhausted by a nonempty directed family
`Nα` of compact open subgroups in characteristic zero, a vector `v` of a smooth representation `ρ`
belongs to `jacquetSubmodule P π ρ` if and only if its compact-open average over some `Nα i`
vanishes. -/
theorem mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero
    {P : Subgroup G} {π : P →* M} {ι : Type*} [Nonempty ι]
    (Nα : ι → OpenSubgroup (unipotentRad P π))
    (hdir : ∀ i j, ∃ r, Nα i ≤ Nα r ∧ Nα j ≤ Nα r)
    (hNα : ∀ i, IsCompact (Nα i : Set (unipotentRad P π)))
    (hcov : (⋃ i, (Nα i : Set (unipotentRad P π))) = Set.univ)
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) (v : V) :
    v ∈ jacquetSubmodule P π ρ ↔
      ∃ i : ι,
        smoothAverage (ρ.comp (unipotentRad P π).subtype)
          (hρ.comp_subtype (unipotentRad P π)) (Nα i) (hNα i) v = 0 := by
  let ρN : Representation k (unipotentRad P π) V := ρ.comp (unipotentRad P π).subtype
  have hρN : ρN.IsSmooth := hρ.comp_subtype (unipotentRad P π)
  have hmono : ∀ {i r : ι}, Nα i ≤ Nα r → ∀ {x : V},
      smoothAverage ρN hρN (Nα i) (hNα i) x = 0 →
      smoothAverage ρN hρN (Nα r) (hNα r) x = 0 := by
    intro i r hir x hx
    have hmem : x ∈ Coinvariants.ker (ρN.comp (Nα i).toSubgroup.subtype) :=
      mem_coinvariantsKer_of_smoothAverage_eq_zero ρN hρN (Nα i) (hNα i) hx
    rw [← LinearMap.mem_ker, ker_smoothAverage]
    have hle : Coinvariants.ker (ρN.comp (Nα i).toSubgroup.subtype) ≤
        Coinvariants.ker (ρN.comp (Nα r).toSubgroup.subtype) := by
      rw [Coinvariants.ker, Submodule.span_le]
      rintro _ ⟨⟨g, w⟩, rfl⟩
      exact Coinvariants.sub_mem_ker (ρ := ρN.comp (Nα r).toSubgroup.subtype) ⟨g.1, hir g.2⟩ w
    exact hle hmem
  refine ⟨fun hv ↦ ?_, ?_⟩
  · refine Submodule.span_induction (p := fun x _ ↦ ∃ i : ι,
        smoothAverage ρN hρN (Nα i) (hNα i) x = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨n, w⟩, rfl⟩
      have hn : n ∈ ⋃ i, (Nα i : Set (unipotentRad P π)) := hcov ▸ Set.mem_univ n
      obtain ⟨i, hni⟩ := Set.mem_iUnion.mp hn
      refine ⟨i, ?_⟩
      rw [map_sub, smoothAverage_ρ_apply ρN hρN (Nα i) (hNα i) hni w, sub_self]
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨i₀, map_zero _⟩
    · rintro x y _ _ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      obtain ⟨r, hr₁, hr₂⟩ := hdir i₁ i₂
      refine ⟨r, ?_⟩
      rw [map_add, hmono hr₁ hi₁, hmono hr₂ hi₂, add_zero]
    · rintro c x _ ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [map_smul, hi, smul_zero]
  · rintro ⟨i, hi⟩
    have hmem : v ∈ Coinvariants.ker (ρN.comp (Nα i).toSubgroup.subtype) :=
      mem_coinvariantsKer_of_smoothAverage_eq_zero ρN hρN (Nα i) (hNα i) hi
    have hle : Coinvariants.ker (ρN.comp (Nα i).toSubgroup.subtype) ≤ jacquetSubmodule P π ρ := by
      rw [Coinvariants.ker, Submodule.span_le]
      rintro _ ⟨⟨x, w⟩, rfl⟩
      exact sub_mem_jacquetSubmodule ρ x.1.2 w
    exact hle hmem

/-- Under the compact-open exhaustion hypothesis on `unipotentRad P π` in characteristic zero,
the Jacquet functor preserves injective `G`-equivariant linear maps between smooth
representations. -/
theorem IntertwiningMap.jacquetMap_injective
    {P : Subgroup G} {π : P →* M} (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ι : Type*} [Nonempty ι]
    (Nα : ι → OpenSubgroup (unipotentRad P π))
    (hdir : ∀ i j, ∃ r, Nα i ≤ Nα r ∧ Nα j ≤ Nα r)
    (hNα : ∀ i, IsCompact (Nα i : Set (unipotentRad P π)))
    (hcov : (⋃ i, (Nα i : Set (unipotentRad P π))) = Set.univ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    Function.Injective (f.jacquetMap P π hπ δ) := by
  intro q₁ q₂ hq
  induction q₁ using Coinvariants.induction_on with | h v₁ => ?_
  induction q₂ using Coinvariants.induction_on with | h v₂ => ?_
  rw [IntertwiningMap.jacquetMap_mk, IntertwiningMap.jacquetMap_mk] at hq
  have hmem₂ : f (v₁ - v₂) ∈ jacquetSubmodule P π ρ₂ := by
    rw [map_sub]
    exact (Coinvariants.mk_eq_iff _).mp hq
  obtain ⟨i, hi⟩ :=
    (mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero Nα hdir hNα hcov hρ₂ _).mp hmem₂
  have hcomm := (f.res (unipotentRad P π).subtype).map_smoothAverage
    (hρ₁.comp_subtype _) (hρ₂.comp_subtype _) (Nα i) (hNα i) (v₁ - v₂)
  rw [IntertwiningMap.coe_res, hi] at hcomm
  have hzero₁ : smoothAverage (ρ₁.comp (unipotentRad P π).subtype)
      (hρ₁.comp_subtype _) (Nα i) (hNα i) (v₁ - v₂) = 0 :=
    hf (hcomm.trans (map_zero f).symm)
  have hmem₁ : v₁ - v₂ ∈ jacquetSubmodule P π ρ₁ :=
    (mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero Nα hdir hNα hcov hρ₁ _).mpr
      ⟨i, hzero₁⟩
  exact (Coinvariants.mk_eq_iff _).mpr hmem₁

/-- Under the compact-open exhaustion hypothesis on `unipotentRad P π` in characteristic zero,
the Jacquet functor preserves exact sequences of `G`-equivariant linear maps between smooth
representations. -/
theorem IntertwiningMap.jacquetMap_exact
    {P : Subgroup G} {π : P →* M} (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ι : Type*} [Nonempty ι]
    (Nα : ι → OpenSubgroup (unipotentRad P π))
    (hdir : ∀ i j, ∃ r, Nα i ≤ Nα r ∧ Nα j ≤ Nα r)
    (hNα : ∀ i, IsCompact (Nα i : Set (unipotentRad P π)))
    (hcov : (⋃ i, (Nα i : Set (unipotentRad P π))) = Set.univ)
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (hρ₂ : ρ₂.IsSmooth) (hρ₃ : ρ₃.IsSmooth)
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hfg : Function.Exact f g) :
    Function.Exact (f.jacquetMap P π hπ δ) (g.jacquetMap P π hπ δ) := by
  intro q₂
  induction q₂ using Coinvariants.induction_on with | h v₂ => ?_
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [IntertwiningMap.jacquetMap_mk] at h
    have hmem₃ : g v₂ ∈ jacquetSubmodule P π ρ₃ := (Coinvariants.mk_eq_zero _).mp h
    obtain ⟨i, hi⟩ :=
      (mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero Nα hdir hNα hcov hρ₃ _).mp hmem₃
    have hcomm := (g.res (unipotentRad P π).subtype).map_smoothAverage
      (hρ₂.comp_subtype _) (hρ₃.comp_subtype _) (Nα i) (hNα i) v₂
    rw [IntertwiningMap.coe_res, hi] at hcomm
    obtain ⟨v₁, hv₁⟩ := (hfg _).mp hcomm
    refine ⟨Coinvariants.mk _ v₁, ?_⟩
    rw [IntertwiningMap.jacquetMap_mk, Coinvariants.mk_eq_iff, hv₁]
    have hsub := smoothAverage_sub_self_mem_coinvariantsKer
      (ρ₂.comp (unipotentRad P π).subtype) (hρ₂.comp_subtype _) (Nα i) (hNα i) v₂
    have hle : Coinvariants.ker
        ((ρ₂.comp (unipotentRad P π).subtype).comp (Nα i).toSubgroup.subtype) ≤
        jacquetSubmodule P π ρ₂ := by
      rw [Coinvariants.ker, Submodule.span_le]
      rintro _ ⟨⟨x, w⟩, rfl⟩
      exact sub_mem_jacquetSubmodule ρ₂ x.1.2 w
    exact hle hsub
  · rintro ⟨q₁, hq₁⟩
    rw [← hq₁]
    induction q₁ using Coinvariants.induction_on with | h v₁ => ?_
    rw [IntertwiningMap.jacquetMap_mk, IntertwiningMap.jacquetMap_mk,
      (hfg (f v₁)).mpr ⟨v₁, rfl⟩, map_zero]

end JacquetExactness

/-! ### Normalized Frobenius reciprocity, supercuspidality, and admissibility -/

section FrobeniusReciprocity

variable {k G M V W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private noncomputable def frobeniusForward (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V}
    {σ : Representation k M W}
    (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)) :
    IntertwiningMap (jacquet P π hπ δ ρ) σ where
  toLinearMap :=
    Coinvariants.lift (ρ.comp (unipotentRad P π).subtype)
      { toFun v := (Φ v : G → W) 1
        map_add' v₁ v₂ := by simp only [map_add]; rfl
        map_smul' c v := by simp only [map_smul, RingHom.id_apply]; rfl }
      fun n ↦ LinearMap.ext fun v ↦ by
        obtain ⟨hnP, hπn⟩ := mem_unipotentRad_iff.mp n.2
        have h1 := congrFun (congrArg Subtype.val
          (IntertwiningMap.isIntertwining _ _ Φ (n : G) v)) 1
        simp only [coe_smoothParabolicInd_apply, one_mul] at h1
        have h2 := (Φ v).2.1 ⟨(n : G), hnP⟩ 1
        simp only [mul_one, hπn, map_one, one_smul, one_apply_eq_self] at h2
        exact h1.trans h2
  isIntertwining' m := by
    obtain ⟨p, rfl⟩ := hπ m
    apply Coinvariants.hom_ext
    ext v
    simp only [LinearMap.comp_apply, jacquet_apply_mk, LinearMap.map_smul_of_tower,
      Coinvariants.lift_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 := congrFun (congrArg Subtype.val
      (IntertwiningMap.isIntertwining _ _ Φ (p : G) v)) 1
    simp only [coe_smoothParabolicInd_apply, one_mul] at h1
    have h2 := (Φ v).2.1 p 1
    simp only [mul_one] at h2
    rw [h1, h2, inv_smul_smul]

private noncomputable def frobeniusBackward (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    {σ : Representation k M W}
    (ψ : IntertwiningMap (jacquet P π hπ δ ρ) σ) :
    IntertwiningMap ρ (smoothParabolicInd P π δ σ) where
  toLinearMap :=
    { toFun v :=
        ⟨fun g ↦ ψ (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)), by
          refine ⟨fun p g ↦ ?_, ?_⟩
          · have hact : Coinvariants.mk (ρ.comp (unipotentRad P π).subtype)
                (ρ ((p : G) * g) v) =
              (δ (π p) : kˣ) • jacquet P π hπ δ ρ (π p)
                (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)) := by
              rw [map_mul, mul_apply_eq_comp, jacquet_apply_mk, smul_inv_smul]
            calc
              ψ (Coinvariants.mk _ (ρ ((p : G) * g) v))
                = ψ.toLinearMap (((δ (π p) : kˣ) : k) • jacquet P π hπ δ ρ (π p)
                    (Coinvariants.mk _ (ρ g v))) := congrArg ψ hact
              _ = ((δ (π p) : kˣ) : k) • ψ (jacquet P π hπ δ ρ (π p)
                    (Coinvariants.mk _ (ρ g v))) := ψ.toLinearMap.map_smul _ _
              _ = (δ (π p) : kˣ) • σ (π p) (ψ (Coinvariants.mk _ (ρ g v))) := by
                  rw [IntertwiningMap.isIntertwining _ _ ψ]
                  rfl
          · obtain ⟨K, hK⟩ := isSmooth_iff.mp hρ v
            refine ⟨K, fun x hx g ↦ ?_⟩
            change ψ (Coinvariants.mk _ (ρ (g * x) v)) = ψ (Coinvariants.mk _ (ρ g v))
            rw [map_mul, mul_apply_eq_comp, hK x hx]⟩
      map_add' v₁ v₂ := Subtype.ext (funext fun g ↦ by simp only [map_add]; rfl)
      map_smul' c v := Subtype.ext (funext fun g ↦ by simp only [map_smul]; rfl) }
  isIntertwining' g₀ := by
    ext v g
    change ψ (Coinvariants.mk _ (ρ g (ρ g₀ v))) = ψ (Coinvariants.mk _ (ρ (g * g₀) v))
    rw [map_mul, mul_apply_eq_comp]

/-- Normalized Frobenius reciprocity: for a smooth representation `ρ` of `G` and any
representation `σ` of `M`, evaluation at `1 : G` defines a canonical `k`-linear isomorphism
`Hom_G(V, Ind_{P, δ}^{sm}(σ)) ≃ₗ[k] Hom_M(r_{P, δ}(V), W)`. -/
noncomputable def smoothParabolicFrobeniusEquiv (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (σ : Representation k M W) :
    IntertwiningMap ρ (smoothParabolicInd P π δ σ) ≃ₗ[k]
      IntertwiningMap (jacquet P π hπ δ ρ) σ where
  toFun := frobeniusForward P π hπ δ
  map_add' Φ₁ Φ₂ := by
    apply IntertwiningMap.ext
    apply Coinvariants.hom_ext
    ext v
    rfl
  map_smul' c Φ := by
    apply IntertwiningMap.ext
    apply Coinvariants.hom_ext
    ext v
    rfl
  invFun := frobeniusBackward P π hπ δ hρ
  left_inv Φ := by
    apply IntertwiningMap.ext
    ext v g
    have h1 := congrFun (congrArg Subtype.val
      (IntertwiningMap.isIntertwining _ _ Φ g v)) 1
    simp only [coe_smoothParabolicInd_apply, one_mul] at h1
    exact h1
  right_inv ψ := by
    apply IntertwiningMap.ext
    apply Coinvariants.hom_ext
    ext v
    change ψ (Coinvariants.mk _ (ρ 1 v)) = ψ (Coinvariants.mk _ v)
    rw [map_one, one_apply_eq_self]

/-- Forward evaluation of `Representation.smoothParabolicFrobeniusEquiv` on coinvariant classes. -/
@[simp, grind =]
theorem smoothParabolicFrobeniusEquiv_apply_mk (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (σ : Representation k M W)
    (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)) (v : V) :
    smoothParabolicFrobeniusEquiv P π hπ δ hρ σ Φ
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) =
      (Φ v : G → W) 1 := by
  rfl

/-- Definitional characterization of `Representation.smoothParabolicFrobeniusEquiv` composed with
the coinvariant quotient map. -/
theorem smoothParabolicFrobeniusEquiv_def (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (σ : Representation k M W)
    (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)) :
    ⇑(smoothParabolicFrobeniusEquiv P π hπ δ hρ σ Φ) ∘
        Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) =
      fun v : V ↦ (Φ v : G → W) 1 := by
  funext v
  exact smoothParabolicFrobeniusEquiv_apply_mk P π hπ δ hρ σ Φ v

/-- Inverse evaluation of `Representation.smoothParabolicFrobeniusEquiv` at `g : G`. -/
@[simp, grind =]
theorem smoothParabolicFrobeniusEquiv_symm_apply_apply (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (δ : M →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (σ : Representation k M W)
    (ψ : IntertwiningMap (jacquet P π hπ δ ρ) σ) (v : V) (g : G) :
    ((smoothParabolicFrobeniusEquiv P π hπ δ hρ σ).symm ψ v : G → W) g =
      ψ (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ g v)) := by
  rfl

end FrobeniusReciprocity

section SupercuspidalityOrthogonality

universe u v w uV

variable {k : Type u} [CommRing k] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {M : Type w} [Group M]
  {V : Type uV} [AddCommGroup V] [Module k V]

/-- Every `G`-intertwining map from a smooth representation `ρ` that is supercuspidal along
`(P, π)` into `smoothParabolicInd P π δ σ` vanishes, for any representation `σ` of `M` in any
universe. -/
theorem IsSupercuspidalAlong.intertwiningMap_eq_zero
    {P : Subgroup G} {π : P →* M} (hπ : Function.Surjective π) {δ : M →* kˣ}
    {ρ : Representation k G V} (hsc : ρ.IsSupercuspidalAlong P π) (hρ : ρ.IsSmooth)
    {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k M W}
    (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)) : Φ = 0 := by
  apply (smoothParabolicFrobeniusEquiv P π hπ δ hρ σ).injective
  rw [map_zero]
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro q
  have hq : q = 0 := @Subsingleton.elim _ (isSupercuspidalAlong_iff.mp hsc) q 0
  rw [hq, map_zero, map_zero]

/-- By Frobenius reciprocity, a smooth representation `ρ` of `G` is supercuspidal along `(P, π)`
if and only if every `G`-intertwining map from `ρ` into `smoothParabolicInd P π δ σ` vanishes for
every representation `σ` of `M`. -/
theorem isSupercuspidalAlong_iff_intertwiningMap_eq_zero
    (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π) (δ : M →* kˣ)
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsSupercuspidalAlong P π ↔
      ∀ (W : Type uV) [AddCommGroup W] [Module k W] (σ : Representation k M W)
        (Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ)), Φ = 0 := by
  refine ⟨fun hsc W _ _ σ Φ ↦ hsc.intertwiningMap_eq_zero hπ hρ Φ, fun h ↦ ?_⟩
  rw [isSupercuspidalAlong_iff]
  refine subsingleton_iff_forall_eq 0 |>.mpr fun q ↦ ?_
  let idJ := IntertwiningMap.id (jacquet P π hπ δ ρ)
  let Φ₀ := (smoothParabolicFrobeniusEquiv P π hπ δ hρ (jacquet P π hπ δ ρ)).symm idJ
  have hΦ₀ : Φ₀ = 0 := h _ (jacquet P π hπ δ ρ) Φ₀
  have hid : idJ = 0 := by
    calc
      idJ = smoothParabolicFrobeniusEquiv P π hπ δ hρ (jacquet P π hπ δ ρ) Φ₀ :=
        ((smoothParabolicFrobeniusEquiv P π hπ δ hρ _).apply_symm_apply idJ).symm
      _ = 0 := by rw [hΦ₀, map_zero]
  have hq := congrArg (fun ψ : IntertwiningMap (jacquet P π hπ δ ρ) (jacquet P π hπ δ ρ) ↦ ψ q)
    hid
  simpa only [idJ, IntertwiningMap.id_apply, IntertwiningMap.coe_zero, Pi.zero_apply] using hq

/-- A smooth representation `ρ` of `G` is `𝒫`-supercuspidal if and only if
`Hom_G(V, Ind_{P_i, δ_i}^{sm}(σ)) = 0` for all `i ∈ I` and all representations `σ` of `M_i`. -/
theorem isSupercuspidalFamily_iff_intertwiningMap_eq_zero
    {ι : Type*} (P : ι → Subgroup G) {M : ι → Type w} [∀ i, Group (M i)]
    (π : ∀ i, P i →* M i) (hπ : ∀ i, Function.Surjective (π i))
    (δ : ∀ i, M i →* kˣ) {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.IsSupercuspidalFamily P π ↔
      ∀ (i : ι) (W : Type uV) [AddCommGroup W] [Module k W]
        (σ : Representation k (M i) W)
        (Φ : IntertwiningMap ρ (smoothParabolicInd (P i) (π i) (δ i) σ)), Φ = 0 := by
  rw [isSupercuspidalFamily_iff]
  exact forall_congr' fun i ↦
    isSupercuspidalAlong_iff_intertwiningMap_eq_zero (P i) (π i) (hπ i) (δ i) hρ

end SupercuspidalityOrthogonality

section DoubleCosetSet

variable {G : Type*} [Group G] [TopologicalSpace G]

private def doubleCosetSet (P : Subgroup G) (K : OpenSubgroup G) (g : G) : Set G :=
  ⋃ p : P, (fun y ↦ (p : G) * g * y) '' (K : Set G)

private theorem self_mem_doubleCosetSet (P : Subgroup G) (K : OpenSubgroup G) (g : G) :
    g ∈ doubleCosetSet P K g :=
  Set.mem_iUnion.mpr ⟨1, 1, K.one_mem, by simp⟩

end DoubleCosetSet

section ParabolicAdmissibility

variable {k G M W : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [AddCommGroup W] [Module k W]

private theorem isOpen_doubleCosetSet (P : Subgroup G) (K : OpenSubgroup G) (g : G) :
    IsOpen (doubleCosetSet P K g) := by
  refine isOpen_iUnion fun p ↦ ?_
  exact (Homeomorph.mulLeft ((p : G) * g)).isOpenMap _ K.isOpen

/-- Under a closed parabolic subgroup `P ≤ G`, a continuous and open Levi projection `π : P →* M`,
an open kernel `δ.ker`, and an Iwasawa decomposition `G = P K₀` for some compact open subgroup
`K₀ ≤ G`, smooth parabolic induction preserves admissibility over any field `k`. -/
theorem IsAdmissible.smoothParabolicInd
    {P : Subgroup G} (hP_closed : IsClosed (P : Set G))
    {π : P →* M} (hπ_cont : Continuous π) (hπ_open : IsOpenMap π)
    {δ : M →* kˣ} (hδ_open : IsOpen (δ.ker : Set M))
    (hIwasawa : ∃ K₀ : OpenSubgroup G, IsCompact (K₀ : Set G) ∧
      ∀ g : G, ∃ p ∈ P, ∃ x ∈ K₀, g = p * x)
    {σ : Representation k M W} (hσ : σ.IsAdmissible) :
    (Representation.smoothParabolicInd P π δ σ).IsAdmissible := by
  rw [isAdmissible_iff]
  refine ⟨isSmooth_smoothParabolicInd P π δ σ, fun K hK ↦ ?_⟩
  classical
  obtain ⟨K₀, hK₀_comp, hPK₀⟩ := hIwasawa
  obtain ⟨t, ht_cov⟩ := hK₀_comp.elim_finite_subcover
    (fun g : G ↦ doubleCosetSet P K g)
    (fun g ↦ isOpen_doubleCosetSet P K g)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, self_mem_doubleCosetSet P K x⟩)
  have hG_cov : ∀ g : G, ∃ g_j ∈ t, ∃ p : P, ∃ x ∈ K, g = (p : G) * g_j * x := by
    intro g
    obtain ⟨p₀, hp₀, x₀, hx₀, rfl⟩ := hPK₀ g
    have hx₀_mem : x₀ ∈ ⋃ i ∈ t, doubleCosetSet P K i := ht_cov hx₀
    obtain ⟨g_j, hgj_t, hgj_coset⟩ := Set.mem_iUnion₂.mp hx₀_mem
    obtain ⟨p₁, x, hxK, rfl⟩ := Set.mem_iUnion.mp hgj_coset
    refine ⟨g_j, hgj_t, ⟨p₀, hp₀⟩ * p₁, x, hxK, ?_⟩
    simp only [Subgroup.coe_mul, mul_assoc]
  let Mj : t → OpenSubgroup M := fun j ↦
    let Kgj : OpenSubgroup G :=
      K.comap (MulAut.conj j.1⁻¹) (IsTopologicalGroup.continuous_conj j.1⁻¹)
    let Pj : OpenSubgroup P := Kgj.comap P.subtype continuous_subtype_val
    let πPj : OpenSubgroup M := ⟨Pj.toSubgroup.map π, hπ_open _ Pj.isOpen⟩
    πPj ⊓ ⟨δ.ker, hδ_open⟩
  have hMj_comp : ∀ j : t, IsCompact ((Mj j : OpenSubgroup M) : Set M) := by
    intro j
    let Kgj : OpenSubgroup G :=
      K.comap (MulAut.conj j.1⁻¹) (IsTopologicalGroup.continuous_conj j.1⁻¹)
    have hKgj_eq : (Kgj : Set G) = (fun y : G ↦ j.1 * y * j.1⁻¹) '' (K : Set G) := by
      ext z
      constructor
      · intro hz
        have hzK : j.1⁻¹ * z * j.1 ∈ K := by
          change (MulAut.conj j.1⁻¹ : G →* G) z ∈ K at hz
          simpa [MulAut.conj_apply] using hz
        refine ⟨j.1⁻¹ * z * j.1, hzK, ?_⟩
        group
      · rintro ⟨y, hyK, rfl⟩
        change (MulAut.conj j.1⁻¹ : G →* G) (j.1 * y * j.1⁻¹) ∈ K
        have heq : (MulAut.conj j.1⁻¹ : G →* G) (j.1 * y * j.1⁻¹) = y := by
          change j.1⁻¹ * (j.1 * y * j.1⁻¹) * j.1⁻¹⁻¹ = y
          group
        rwa [heq]
    have hKgj_comp : IsCompact (Kgj : Set G) := by
      rw [hKgj_eq]
      exact hK.image (IsTopologicalGroup.continuous_conj j.1)
    have hPj_image :
        Subtype.val '' (((Kgj.comap P.subtype continuous_subtype_val : OpenSubgroup P) : Set P)) =
          (P : Set G) ∩ (Kgj : Set G) := by
      ext z
      constructor
      · rintro ⟨⟨a, haP⟩, haK, rfl⟩
        exact ⟨haP, haK⟩
      · rintro ⟨hzP, hzK⟩
        exact ⟨⟨z, hzP⟩, hzK, rfl⟩
    have hPj_comp : IsCompact
        ((Kgj.comap P.subtype continuous_subtype_val : OpenSubgroup P) : Set P) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, hPj_image]
      exact hKgj_comp.inter_left hP_closed
    have hπPj_comp : IsCompact
        (π '' ((Kgj.comap P.subtype continuous_subtype_val : OpenSubgroup P) : Set P)) :=
      hPj_comp.image hπ_cont
    have hKδ_closed : IsClosed ((⟨δ.ker, hδ_open⟩ : OpenSubgroup M) : Set M) :=
      OpenSubgroup.isClosed ⟨δ.ker, hδ_open⟩
    exact hπPj_comp.inter_right hKδ_closed
  have hev_mem : ∀ (f : invariants
      ((Representation.smoothParabolicInd P π δ σ).comp K.toSubgroup.subtype)) (j : t),
      (f.1 : G → W) j.1 ∈ invariants (σ.comp (Mj j).toSubgroup.subtype) := by
    intro f j m
    rcases m.2 with ⟨⟨p, hp_conj, hπp⟩, hmδ⟩
    have hxK : j.1⁻¹ * (p : G) * j.1 ∈ K := by
      change (MulAut.conj j.1⁻¹ : G →* G) (p : G) ∈ K at hp_conj
      simpa [MulAut.conj_apply] using hp_conj
    have hfR : (f.1 : G → W) (j.1 * (j.1⁻¹ * (p : G) * j.1)) = (f.1 : G → W) j.1 :=
      congrFun (congrArg Subtype.val (f.2 ⟨j.1⁻¹ * (p : G) * j.1, hxK⟩)) j.1
    have hmul : j.1 * (j.1⁻¹ * (p : G) * j.1) = (p : G) * j.1 := by group
    rw [hmul] at hfR
    have hfL := f.1.2.1 p j.1
    have hδm : δ m.1 = 1 := hmδ
    change σ m.1 ((f.1 : G → W) j.1) = (f.1 : G → W) j.1
    calc
      σ m.1 ((f.1 : G → W) j.1)
        = (δ m.1 : kˣ) • σ m.1 ((f.1 : G → W) j.1) := by rw [hδm, one_smul]
      _ = (δ (π p) : kˣ) • σ (π p) ((f.1 : G → W) j.1) := by rw [hπp]
      _ = (f.1 : G → W) ((p : G) * j.1) := hfL.symm
      _ = (f.1 : G → W) j.1 := hfR
  let evMap : invariants
      ((Representation.smoothParabolicInd P π δ σ).comp K.toSubgroup.subtype) →ₗ[k]
      ∀ j : t, invariants (σ.comp (Mj j).toSubgroup.subtype) :=
    { toFun f j := ⟨(f.1 : G → W) j.1, hev_mem f j⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev_inj : Function.Injective evMap := by
    intro f₁ f₂ hf
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨g_j, hgj_t, p, x, hxK, rfl⟩ := hG_cov g
    have hgj_eq : (f₁.1 : G → W) g_j = (f₂.1 : G → W) g_j :=
      congrArg Subtype.val (congrFun hf ⟨g_j, hgj_t⟩)
    have hfR₁ : (f₁.1 : G → W) ((p : G) * g_j * x) = (f₁.1 : G → W) ((p : G) * g_j) :=
      congrFun (congrArg Subtype.val (f₁.2 ⟨x, hxK⟩)) ((p : G) * g_j)
    have hfR₂ : (f₂.1 : G → W) ((p : G) * g_j * x) = (f₂.1 : G → W) ((p : G) * g_j) :=
      congrFun (congrArg Subtype.val (f₂.2 ⟨x, hxK⟩)) ((p : G) * g_j)
    rw [hfR₁, hfR₂, f₁.1.2.1 p g_j, f₂.1.2.1 p g_j, hgj_eq]
  have hfin_factors : ∀ j : t, Module.Finite k (invariants (σ.comp (Mj j).toSubgroup.subtype)) :=
    fun j ↦ hσ.finite_invariants (Mj j) (hMj_comp j)
  exact Module.Finite.of_injective evMap hev_inj

end ParabolicAdmissibility

end Representation
