module

public import PaperLib.CategoryTheory.Galois.Restriction.Basic

import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Categorical Dictionary for Restriction of Finite Continuous Actions

This module establishes the Galois-category dictionary for the restriction functor
`ContAction.res FintypeCat.{u} φ` along a continuous group homomorphism `φ : G →ₜ* H` between
compact and profinite topological groups, building on
`PaperLib.CategoryTheory.Galois.Restriction.Basic`:

1. **Monoid and topological-group restriction properties**:
   faithfulness (`instFaithfulRes`), isomorphism reflection (`instReflectsIsomorphismsRes`), and
   surjectivity/fullness implications for `PreservesIsConnected`.
2. **Surjectivity, injectivity, and equivalence dictionaries**:
   `tfae_surjective_res`, `forall_mono_res_iff_ker_le_iInf`, `tfae_injective_res`, and
   `isEquivalence_res_iff_bijective`.
3. **Triviality and exact-sequence criteria, with non-vacuity examples**:
   `eq_one_iff_forall_res_smul_eq`, `eq_one_iff_forall_isConnected_res_smul_eq`,
   `range_eq_ker_iff_forall_isConnected_mono_res`, and finite discrete 2-group examples.

## Main declarations

- `ContAction.instFaithfulRes`, `ContAction.instReflectsIsomorphismsRes`,
  `ContAction.full_res_of_surjective`, `ContAction.preservesIsConnected_res_of_surjective`,
  `ContAction.preservesIsConnected_res_of_full`
- `ContAction.surjective_iff_preservesIsConnected_res`, `ContAction.surjective_iff_full_res`,
  `ContAction.full_res_iff_preservesIsConnected_res`, `ContAction.tfae_surjective_res`
- `ContAction.exists_mono_res_of_injective`,
  `ContAction.exists_galois_subquotient_res_of_injective`,
  `ContAction.forall_mono_res_iff_ker_le_iInf`, `ContAction.injective_iff_forall_mono_res`,
  `ContAction.injective_iff_forall_galois_subquotient_res`, `ContAction.tfae_injective_res`,
  `ContAction.isEquivalence_res_iff_bijective`
- `ContAction.eq_one_iff_forall_res_smul_eq`,
  `ContAction.eq_one_iff_forall_isConnected_res_smul_eq`,
  `ContAction.range_eq_ker_iff_forall_isConnected_mono_res`
- `ContAction.exists_nontrivial_injective_not_surjective_res`,
  `ContAction.exists_nontrivial_surjective_not_injective_res`,
  `ContAction.exists_nontrivial_exact_res`
-/

public section

universe u u₁ u₂ u₃

open CategoryTheory Limits PreGaloisCategory FintypeCatDiscrete

namespace ContAction

section ResMonoid
variable {G : Type u₁} {H : Type u₂} [Monoid G] [TopologicalSpace G]
  [Monoid H] [TopologicalSpace H]

/-- Restriction `ContAction.res FintypeCat.{u} φ` along any continuous monoid homomorphism `φ` is
faithful. -/
instance instFaithfulRes (φ : G →ₜ* H) : (ContAction.res FintypeCat.{u} φ).Faithful where
  map_injective {_ _} _ _ h := by
    ext : 2
    exact congrArg (fun m ↦ m.hom.hom) h

/-- Restriction `ContAction.res FintypeCat.{u} φ` along any continuous monoid homomorphism `φ`
reflects isomorphisms. -/
instance instReflectsIsomorphismsRes (φ : G →ₜ* H) :
    (ContAction.res FintypeCat.{u} φ).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have : IsIso f.hom.hom := by
      change IsIso (((ContAction.res FintypeCat.{u} φ).map f).hom.hom)
      exact (forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}).map_isIso
        ((ContAction.res FintypeCat.{u} φ).map f)
    have : IsIso ((Action.isContinuous FintypeCat.{u} H).ι.map f) :=
      Action.isIso_of_hom_isIso f.hom
    exact isIso_of_reflects_iso f (Action.isContinuous FintypeCat.{u} H).ι

/-- If `φ : G →ₜ* H` is surjective, `ContAction.res FintypeCat.{u} φ` is full. -/
theorem full_res_of_surjective {φ : G →ₜ* H} (hφ : Function.Surjective φ) :
    (ContAction.res FintypeCat.{u} φ).Full where
  map_surjective {_ _} f :=
    ⟨ObjectProperty.homMk ⟨f.hom.hom, fun h ↦ by obtain ⟨g, rfl⟩ := hφ h; exact f.hom.comm g⟩,
      by ext : 2; rfl⟩

end ResMonoid

section ResTopologicalGroup
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- If `φ : G →ₜ* H` is surjective, `ContAction.res FintypeCat.{u} φ` preserves connected
objects. -/
theorem preservesIsConnected_res_of_surjective {φ : G →ₜ* H} (hφ : Function.Surjective φ) :
    PreservesIsConnected (ContAction.res FintypeCat.{u} φ) where
  preserves {Y} hY := by
    rw [isConnected_iff_isPretransitive] at hY ⊢
    rcases hY with ⟨hne, htrans⟩
    refine ⟨hne, ⟨fun x y ↦ ?_⟩⟩
    obtain ⟨h, hh⟩ := @MulAction.exists_smul_eq H Y.obj.V _ htrans x y
    obtain ⟨g, rfl⟩ := hφ h
    exact ⟨g, hh⟩

/-- If `ContAction.res FintypeCat.{u} φ` is full, then it preserves connected objects. -/
theorem preservesIsConnected_res_of_full {φ : G →ₜ* H}
    (hfull : (ContAction.res FintypeCat.{u} φ).Full) :
    PreservesIsConnected (ContAction.res FintypeCat.{u} φ) where
  preserves {Y} hY := by
    let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
    let F_H := forget₂ (ContAction FintypeCat.{u} H) FintypeCat.{u}
    obtain ⟨y₀⟩ : Nonempty (((ContAction.res FintypeCat.{u} φ).obj Y).obj.V) :=
      nonempty_fiber_of_isConnected F_H Y
    refine ⟨not_initial_of_inhabited F_G y₀, fun Z i _ hZ ↦ ?_⟩
    obtain ⟨z₀⟩ := (not_initial_iff_fiber_nonempty F_G Z).mp hZ
    let S : Set Y.obj.V := Set.range (F_G.map i)
    let B : FintypeCat.{u} := FintypeCat.of (ULift.{u} Bool)
    let TwoH : ContAction FintypeCat.{u} H :=
      ⟨Action.trivial H B, Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ rfl⟩
    classical
    let χG : (ContAction.res FintypeCat.{u} φ).obj Y ⟶
        (ContAction.res FintypeCat.{u} φ).obj TwoH :=
      ObjectProperty.homMk
        { hom := FintypeCat.homMk fun y ↦ ULift.up (decide (y ∈ S))
          comm := fun g ↦ FintypeCat.hom_ext _ _ fun (y : Y.obj.V) ↦ by
            change ULift.up (decide ((φ g • y : Y.obj.V) ∈ S)) = ULift.up (decide (y ∈ S))
            congr 2
            apply propext
            constructor
            · rintro ⟨z, hz⟩
              refine ⟨g⁻¹ • z, ?_⟩
              let yz : Y.obj.V := F_G.map i z
              have hcomm : (F_G.map i (g⁻¹ • z) : Y.obj.V) = φ g⁻¹ • yz :=
                ConcreteCategory.congr_hom (i.hom.comm g⁻¹) z
              have hz' : yz = φ g • y := hz
              change (F_G.map i (g⁻¹ • z) : Y.obj.V) = y
              rw [hcomm, hz', map_inv, inv_smul_smul]
            · rintro ⟨z, rfl⟩
              exact ⟨g • z, ConcreteCategory.congr_hom (i.hom.comm g) z⟩ }
    obtain ⟨χH, hχH⟩ := hfull.map_surjective χG
    have hS_inv (h : H) (y : Y.obj.V) (hy : y ∈ S) : h • y ∈ S := by
      have hcomm : F_H.map χH (h • y) = h • F_H.map χH y :=
        ConcreteCategory.congr_hom (χH.hom.comm h) y
      have htriv : (h • F_H.map χH y : B) = F_H.map χH y := rfl
      have hχ_eq : F_H.map χH = F_G.map χG := congrArg (fun m ↦ m.hom.hom) hχH
      have hcomm' : F_G.map χG (h • y) = F_G.map χG y := by
        rw [← hχ_eq]
        exact hcomm.trans htriv
      change ULift.up (decide (h • y ∈ S)) = ULift.up (decide (y ∈ S)) at hcomm'
      simpa [hy] using ULift.up.inj hcomm'
    have : IsIso (F_G.map i) := by
      refine (ConcreteCategory.isIso_iff_bijective (F_G.map i)).mpr
        ⟨ConcreteCategory.injective_of_mono_of_preservesPullback (F_G.map i), fun y ↦ ?_⟩
      have htransH := ((isConnected_iff_isPretransitive Y).mp hY).2
      obtain ⟨h, hh⟩ :=
        @MulAction.exists_smul_eq H Y.obj.V _ htransH (F_G.map i z₀ : Y.obj.V) (y : Y.obj.V)
      rw [← hh]
      exact hS_inv h (F_G.map i z₀) ⟨z₀, rfl⟩
    exact isIso_of_reflects_iso i F_G

private theorem forall_mono_res_of_connected {φ : G →ₜ* H}
    (hconn : ∀ X : ContAction FintypeCat.{u} G, IsConnected X →
      ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
        Mono i)
    (X : ContAction FintypeCat.{u} G) :
    ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
      Mono i := by
  let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  let F_H := forget₂ (ContAction FintypeCat.{u} H) FintypeCat.{u}
  obtain ⟨ι, _, f, u, hc⟩ := has_decomp_connected_components' X
  have : Fintype ι := Fintype.ofFinite ι
  choose Y j _ using fun k ↦ hconn (f k) (hc k)
  let m : ∐ f ⟶ (ContAction.res FintypeCat.{u} φ).obj (∐ Y) :=
    Sigma.desc fun k ↦ j k ≫ (ContAction.res FintypeCat.{u} φ).map (Sigma.ι Y k)
  have hm : Mono m := by
    refine F_G.mono_of_mono_map (ConcreteCategory.mono_of_injective _ fun a b hab ↦ ?_)
    let c1 := F_G.mapCocone (Cofan.mk (∐ f) (Sigma.ι f))
    have hc1 : IsColimit c1 := isColimitOfPreserves F_G (coproductIsCoproduct f)
    obtain ⟨⟨k₁⟩, x₁, rfl : F_G.map (Sigma.ι f k₁) x₁ = a⟩ :=
      Limits.FintypeCat.jointly_surjective (Discrete.functor f ⋙ F_G) c1 hc1 a
    obtain ⟨⟨k₂⟩, x₂, rfl : F_G.map (Sigma.ι f k₂) x₂ = b⟩ :=
      Limits.FintypeCat.jointly_surjective (Discrete.functor f ⋙ F_G) c1 hc1 b
    have hcomm (k : ι) (x : F_G.obj (f k)) :
        F_G.map m (F_G.map (Sigma.ι f k) x) = F_H.map (Sigma.ι Y k) (F_G.map (j k) x) := by
      have hmap := congrArg F_G.map (Sigma.ι_comp_desc
        (fun k ↦ j k ≫ (ContAction.res FintypeCat.{u} φ).map (Sigma.ι Y k)) k)
      rw [F_G.map_comp, F_G.map_comp] at hmap
      exact ConcreteCategory.congr_hom hmap x
    rw [hcomm k₁ x₁, hcomm k₂ x₂] at hab
    classical
    by_cases hk : k₁ = k₂
    · subst hk
      rw [ConcreteCategory.injective_of_mono_of_preservesPullback (F_G.map (j k₁))
        (ConcreteCategory.injective_of_mono_of_preservesPullback (F_H.map (Sigma.ι Y k₁)) hab)]
    · exfalso
      let B : FintypeCat.{u} := FintypeCat.of (ULift.{u} Bool)
      let hc2 := isColimitOfPreserves F_H (coproductIsCoproduct Y)
      let sB : Cocone (Discrete.functor Y ⋙ F_H) :=
        ⟨B, Discrete.natTrans fun ⟨k⟩ ↦ FintypeCat.homMk fun _ ↦ ULift.up (decide (k = k₁))⟩
      have hfac (k : ι) (y : F_H.obj (Y k)) :
          hc2.desc sB (F_H.map (Sigma.ι Y k) y) = ULift.up (decide (k = k₁)) :=
        ConcreteCategory.congr_hom (hc2.fac sB ⟨k⟩) y
      have h1 := hfac k₁ (F_G.map (j k₁) x₁)
      rw [hab, hfac k₂ (F_G.map (j k₂) x₂)] at h1
      simpa [Ne.symm hk] using ULift.up.inj h1
  exact ⟨∐ Y, u.inv ≫ m, mono_comp _ _⟩

end ResTopologicalGroup

section SurjectivityDictionary
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]

/-- For a continuous group homomorphism `φ : G →ₜ* H` from a compact topological group into a
profinite group, `φ` is surjective if and only if `ContAction.res FintypeCat.{u} φ` preserves
connected objects. -/
theorem surjective_iff_preservesIsConnected_res (φ : G →ₜ* H) :
    Function.Surjective φ ↔ PreservesIsConnected (ContAction.res FintypeCat.{u} φ) := by
  refine ⟨preservesIsConnected_res_of_surjective, fun hconn ↦ ?_⟩
  by_contra hnot
  let R : ClosedSubgroup H := ⟨φ.toMonoidHom.range, (isCompact_range φ.continuous).isClosed⟩
  have hnot_top : ¬ (⊤ : Subgroup H) ≤ R.toSubgroup :=
    fun htop ↦ hnot fun y ↦ htop (Subgroup.mem_top y)
  have heq := ProfiniteGrp.closedSubgroup_eq_sInf_open R
  have hex : ∃ U : OpenSubgroup H, φ.toMonoidHom.range ≤ U.toSubgroup ∧ U.toSubgroup ≠ ⊤ := by
    by_contra! hall
    apply hnot_top
    rw [show R.toSubgroup = sInf {N : Subgroup H | IsOpen (N : Set H) ∧ R.toSubgroup ≤ N} from heq]
    exact le_sInf fun N hN ↦ le_of_eq (hall ⟨N, hN.1⟩ hN.2).symm
  obtain ⟨U, hle, hU_ne_top⟩ := hex
  obtain ⟨y, hy⟩ : ∃ y : H, y ∉ U.toSubgroup := by
    by_contra! hmem
    exact hU_ne_top (eq_top_iff.mpr fun z _ ↦ hmem z)
  have hconnQ : IsConnected ((ContAction.res FintypeCat.{u} φ).obj (quotient.{u} U)) :=
    @PreservesIsConnected.preserves _ _ _ _ (ContAction.res FintypeCat.{u} φ) hconn
      (quotient.{u} U) (isConnected_quotient U)
  obtain ⟨_, htrans⟩ := (isConnected_iff_isPretransitive _).mp hconnQ
  let q1 : H ⧸ U.toSubgroup := ((1 : H) : H ⧸ U.toSubgroup)
  let qy : H ⧸ U.toSubgroup := (y : H ⧸ U.toSubgroup)
  obtain ⟨g, hg⟩ := @MulAction.exists_smul_eq G
    ((ContAction.res FintypeCat.{u} φ).obj (quotient.{u} U)).obj.V _ htrans
    ((quotientEquiv.{u} U).symm q1) ((quotientEquiv.{u} U).symm qy)
  have hg_val : (φ g • (quotientEquiv.{u} U).symm q1 : (quotient.{u} U).obj.V) =
      (quotientEquiv.{u} U).symm qy := hg
  have h1 := congrArg (quotientEquiv.{u} U) hg_val
  rw [quotientEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have hg'' : ((φ g * 1 : H) : H ⧸ U.toSubgroup) = (y : H ⧸ U.toSubgroup) := h1
  rw [mul_one, QuotientGroup.eq] at hg''
  exact hy (by simpa using U.toSubgroup.mul_mem (hle ⟨g, rfl⟩) hg'')

/-- For `φ : G →ₜ* H` from a compact topological group into a profinite group, `φ` is surjective
if and only if `ContAction.res FintypeCat.{u} φ` is full. -/
theorem surjective_iff_full_res (φ : G →ₜ* H) :
    Function.Surjective φ ↔ (ContAction.res FintypeCat.{u} φ).Full :=
  ⟨full_res_of_surjective,
    fun hfull ↦ (surjective_iff_preservesIsConnected_res.{u} φ).mpr
      (preservesIsConnected_res_of_full hfull)⟩

/-- For `φ : G →ₜ* H` from a compact topological group into a profinite group, fullness of
`ContAction.res FintypeCat.{u} φ` is equivalent to preservation of connected objects. -/
theorem full_res_iff_preservesIsConnected_res (φ : G →ₜ* H) :
    (ContAction.res FintypeCat.{u} φ).Full ↔
      PreservesIsConnected (ContAction.res FintypeCat.{u} φ) :=
  (surjective_iff_full_res.{u} φ).symm.trans (surjective_iff_preservesIsConnected_res.{u} φ)

/-- Three-way equivalence characterizing surjectivity of `φ : G →ₜ* H` from a compact topological
group into a profinite group via `ContAction.res FintypeCat.{u} φ`. -/
theorem tfae_surjective_res (φ : G →ₜ* H) :
    List.TFAE
      [Function.Surjective φ,
        PreservesIsConnected (ContAction.res FintypeCat.{u} φ),
        (ContAction.res FintypeCat.{u} φ).Full] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ← surjective_iff_preservesIsConnected_res.{u} φ, ← surjective_iff_full_res.{u} φ,
    iff_self, and_self]

end SurjectivityDictionary

section QuotientComapHom
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

private theorem mem_of_quotient_smul_one {N : OpenSubgroup G} {g : G}
    (h1 : quotientEquiv.{u} N (g • (quotientEquiv.{u} N).symm ((1 : G) : G ⧸ N.toSubgroup)) =
      ((1 : G) : G ⧸ N.toSubgroup)) :
    g ∈ N.toSubgroup := by
  rw [quotientEquiv_smul, Equiv.apply_symm_apply] at h1
  have h1' : ((g * 1 : G) : G ⧸ N.toSubgroup) = ((1 : G) : G ⧸ N.toSubgroup) := h1
  rw [mul_one, QuotientGroup.eq] at h1'
  simpa using N.toSubgroup.inv_mem h1'

private noncomputable def quotientMapOfComapLe {φ : G →ₜ* H} {U : OpenSubgroup G}
    {V : OpenSubgroup H} (hle : U ≤ V.comap φ.toMonoidHom φ.continuous) :
    quotient.{u} U ⟶ (ContAction.res FintypeCat.{u} φ).obj (quotient.{u} V) :=
  let i_map : G ⧸ U.toSubgroup → H ⧸ V.toSubgroup :=
    Quotient.lift (fun g ↦ (φ g : H ⧸ V.toSubgroup)) fun a b hab ↦
      Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
        have hmem : φ (a⁻¹ * b) ∈ V := hle (QuotientGroup.leftRel_apply.mp hab)
        rwa [map_mul, map_inv] at hmem
  let f_raw : (quotient.{u} U).obj.V ⟶
      ((ContAction.res FintypeCat.{u} φ).obj (quotient.{u} V)).obj.V :=
    FintypeCat.homMk fun z ↦
      show ((ContAction.res FintypeCat.{u} φ).obj (quotient.{u} V)).obj.V from
        (quotientEquiv.{u} V).symm (i_map (quotientEquiv.{u} U z))
  ObjectProperty.homMk
    { hom := f_raw
      comm := fun g ↦ FintypeCat.hom_ext _ _ fun z ↦ (quotientEquiv.{u} V).injective <| by
        change quotientEquiv.{u} V
            ((quotientEquiv.{u} V).symm (i_map (quotientEquiv.{u} U (g • z)))) =
          quotientEquiv.{u} V (φ g • (quotientEquiv.{u} V).symm (i_map (quotientEquiv.{u} U z)))
        rw [Equiv.apply_symm_apply, quotientEquiv_smul, quotientEquiv_smul, Equiv.apply_symm_apply]
        obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (quotientEquiv.{u} U z)
        rw [← ha]
        change (φ (g * a) : H ⧸ V.toSubgroup) = (φ g * φ a : H ⧸ V.toSubgroup)
        rw [map_mul] }

private theorem mono_quotientMapOfComapEq {φ : G →ₜ* H} {U : OpenSubgroup G}
    {V : OpenSubgroup H} (hV : V.comap φ.toMonoidHom φ.continuous = U) :
    Mono (quotientMapOfComapLe.{u} (le_of_eq hV.symm)) := by
  let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  refine F_G.mono_of_mono_map (ConcreteCategory.mono_of_injective _ fun z₁ z₂ hz ↦ ?_)
  apply (quotientEquiv.{u} U).injective
  have hz' := (quotientEquiv.{u} V).symm.injective hz
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (quotientEquiv.{u} U z₁)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (quotientEquiv.{u} U z₂)
  rw [← ha, ← hb] at hz' ⊢
  change (φ a : H ⧸ V.toSubgroup) = (φ b : H ⧸ V.toSubgroup) at hz'
  rw [QuotientGroup.eq, ← map_inv, ← map_mul] at hz'
  have hmem : a⁻¹ * b ∈ V.comap φ.toMonoidHom φ.continuous := hz'
  rw [hV] at hmem
  exact QuotientGroup.eq.mpr hmem

end QuotientComapHom

section InjectivityForward
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- If `φ : G →ₜ* H` from a compact topological group into a profinite group is injective, then
every object `X` of `ContAction FintypeCat.{u} G` embeds monomorphically into the restriction of
an object of `ContAction FintypeCat.{u} H`. -/
theorem exists_mono_res_of_injective {φ : G →ₜ* H} (hφ : Function.Injective φ)
    (X : ContAction FintypeCat.{u} G) :
    ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
      Mono i := by
  refine forall_mono_res_of_connected (fun W hW ↦ ?_) X
  obtain ⟨w⟩ := ((isConnected_iff_isPretransitive W).mp hW).1
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G w,
    have : ContinuousSMul G W.obj.V := W.property
    stabilizer_isOpen G w⟩
  obtain ⟨V, hV⟩ := ProfiniteGrp.exists_openSubgroup_comap_eq_of_injective hφ U
  have : Mono (quotientMapOfComapLe.{u} (le_of_eq hV.symm)) := mono_quotientMapOfComapEq hV
  exact ⟨quotient.{u} V,
    (isoQuotientStabilizer W w).hom ≫ quotientMapOfComapLe.{u} (le_of_eq hV.symm),
    mono_comp _ _⟩

/-- If `φ : G →ₜ* H` from a compact topological group into a profinite group is injective, then
every connected object `X` of `ContAction FintypeCat.{u} G` is a quotient of a subobject of the
restriction of a Galois object `Y` of `ContAction FintypeCat.{u} H`. -/
theorem exists_galois_subquotient_res_of_injective {φ : G →ₜ* H} (hφ : Function.Injective φ)
    (X : ContAction FintypeCat.{u} G) (hX : IsConnected X) :
    ∃ (Y : ContAction FintypeCat.{u} H) (_ : IsGalois Y) (Z : ContAction FintypeCat.{u} G)
      (i : Z ⟶ (ContAction.res FintypeCat.{u} φ).obj Y) (q : Z ⟶ X),
      Mono i ∧ Epi q := by
  obtain ⟨x⟩ := ((isConnected_iff_isPretransitive X).mp hX).1
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G x,
    have : ContinuousSMul G X.obj.V := X.property
    stabilizer_isOpen G x⟩
  obtain ⟨N, hNle⟩ := ProfiniteGrp.exists_openNormalSubgroup_comap_le_of_injective hφ U
  let N_G : OpenSubgroup G := N.toOpenSubgroup.comap φ.toMonoidHom φ.continuous
  let Y : ContAction FintypeCat.{u} H := quotient.{u} N.toOpenSubgroup
  let Z : ContAction FintypeCat.{u} G := quotient.{u} N_G
  let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  let q_map : G ⧸ N_G.toSubgroup → G ⧸ U.toSubgroup :=
    Quotient.lift (fun g ↦ (g : G ⧸ U.toSubgroup)) fun a b hab ↦
      Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| hNle (QuotientGroup.leftRel_apply.mp hab)
  let q_U : Z ⟶ quotient.{u} U :=
    ObjectProperty.homMk
      { hom := FintypeCat.homMk fun z ↦ (quotientEquiv.{u} U).symm (q_map (quotientEquiv.{u} N_G z))
        comm := fun g ↦ FintypeCat.hom_ext _ _ fun z ↦ (quotientEquiv.{u} U).injective <| by
          change quotientEquiv.{u} U
            ((quotientEquiv.{u} U).symm (q_map (quotientEquiv.{u} N_G (g • z)))) =
            quotientEquiv.{u} U
              (g • (quotientEquiv.{u} U).symm (q_map (quotientEquiv.{u} N_G z)))
          rw [Equiv.apply_symm_apply, quotientEquiv_smul, quotientEquiv_smul,
            Equiv.apply_symm_apply]
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (quotientEquiv.{u} N_G z)
          rw [← ha]
          rfl }
  let q : Z ⟶ X := q_U ≫ (isoQuotientStabilizer X x).inv
  have : Nonempty (F_G.obj Z) := nonempty_fiber_of_isConnected F_G Z
  exact ⟨Y, inferInstance, Z, quotientMapOfComapLe.{u} (le_refl N_G), q,
    mono_quotientMapOfComapEq rfl, epi_of_nonempty_of_isConnected F_G q⟩

/-- For a continuous homomorphism `φ : G →ₜ* H` from a compact topological group `G` into a
profinite group `H`, every object of `ContAction FintypeCat.{u} G` embeds monomorphically into the
restriction of an object of `ContAction FintypeCat.{u} H` if and only if
`φ.toMonoidHom.ker ≤ ⨅ U : OpenSubgroup G, U.toSubgroup`. -/
theorem forall_mono_res_iff_ker_le_iInf (φ : G →ₜ* H) :
    (∀ X : ContAction FintypeCat.{u} G,
      ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
        Mono i) ↔
      φ.toMonoidHom.ker ≤ ⨅ U : OpenSubgroup G, U.toSubgroup := by
  constructor
  · intro h
    rw [le_iInf_iff]
    intro U g hg
    have hφg : φ g = 1 := MonoidHom.mem_ker.mp hg
    let q₁ : G ⧸ U.toSubgroup := ((1 : G) : G ⧸ U.toSubgroup)
    let x₀ : (quotient.{u} U).obj.V := (quotientEquiv.{u} U).symm q₁
    obtain ⟨Y, i, _⟩ := h (quotient.{u} U)
    let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
    have hgx₀ : g • x₀ = x₀ := by
      apply ConcreteCategory.injective_of_mono_of_preservesPullback (F_G.map i)
      let yx₀ : Y.obj.V := F_G.map i x₀
      have hcomm : (F_G.map i (g • x₀) : Y.obj.V) = φ g • yx₀ :=
        ConcreteCategory.congr_hom (i.hom.comm g) x₀
      change (F_G.map i (g • x₀) : Y.obj.V) = yx₀
      rw [hcomm, hφg, one_smul]
    have h1 := congrArg (quotientEquiv.{u} U) hgx₀
    rw [Equiv.apply_symm_apply] at h1
    exact mem_of_quotient_smul_one h1
  · intro hker X
    have hcomap := (ProfiniteGrp.forall_exists_openSubgroup_comap_eq_iff_ker_le_iInf φ).mpr hker
    refine forall_mono_res_of_connected (fun W hW ↦ ?_) X
    obtain ⟨w⟩ := ((isConnected_iff_isPretransitive W).mp hW).1
    let U : OpenSubgroup G := ⟨MulAction.stabilizer G w,
      have : ContinuousSMul G W.obj.V := W.property
      stabilizer_isOpen G w⟩
    obtain ⟨V, hV⟩ := hcomap U
    have : Mono (quotientMapOfComapLe.{u} (le_of_eq hV.symm)) := mono_quotientMapOfComapEq hV
    exact ⟨quotient.{u} V,
      (isoQuotientStabilizer W w).hom ≫ quotientMapOfComapLe.{u} (le_of_eq hV.symm),
      mono_comp _ _⟩

end InjectivityForward

section InjectivityAndEquivalenceDictionary
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- A continuous homomorphism `φ : G →ₜ* H` between profinite groups is injective if and only if
every object of `ContAction FintypeCat.{u} G` embeds monomorphically into the restriction of an
object of `ContAction FintypeCat.{u} H`. -/
theorem injective_iff_forall_mono_res (φ : G →ₜ* H) :
    Function.Injective φ ↔
      ∀ X : ContAction FintypeCat.{u} G,
        ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
          Mono i := by
  refine ⟨exists_mono_res_of_injective, fun h ↦ ?_⟩
  change Function.Injective φ.toMonoidHom
  rw [← φ.toMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  have hφg : φ g = 1 := MonoidHom.mem_ker.mp hg
  refine eq_one_of_forall_smul_eq_univ.{u} g fun X x ↦ ?_
  obtain ⟨Y, i, _⟩ := h X
  let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (F_G.map i)
  let yx : Y.obj.V := F_G.map i x
  have hcomm : (F_G.map i (g • x) : Y.obj.V) = φ g • yx :=
    ConcreteCategory.congr_hom (i.hom.comm g) x
  change (F_G.map i (g • x) : Y.obj.V) = yx
  rw [hcomm, hφg, one_smul]

/-- A continuous homomorphism `φ : G →ₜ* H` between profinite groups is injective if and only if
every connected object of `ContAction FintypeCat.{u} G` is a quotient of a subobject of the
restriction of a Galois object of `ContAction FintypeCat.{u} H`. -/
theorem injective_iff_forall_galois_subquotient_res (φ : G →ₜ* H) :
    Function.Injective φ ↔
      ∀ X : ContAction FintypeCat.{u} G, IsConnected X →
        ∃ (Y : ContAction FintypeCat.{u} H) (_ : IsGalois Y) (Z : ContAction FintypeCat.{u} G)
          (i : Z ⟶ (ContAction.res FintypeCat.{u} φ).obj Y) (q : Z ⟶ X),
          Mono i ∧ Epi q := by
  refine ⟨exists_galois_subquotient_res_of_injective, fun h ↦ ?_⟩
  change Function.Injective φ.toMonoidHom
  rw [← φ.toMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  have hφg : φ g = 1 := MonoidHom.mem_ker.mp hg
  by_contra hg_ne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm hg_ne)
  obtain ⟨Y, _, Z, i, q, _, _⟩ :=
    h (quotient.{u} N.toOpenSubgroup) (isConnected_quotient N.toOpenSubgroup)
  let F_G := forget₂ (ContAction FintypeCat.{u} G) FintypeCat.{u}
  let q1 : G ⧸ N.toSubgroup := ((1 : G) : G ⧸ N.toSubgroup)
  obtain ⟨z, hz⟩ := surjective_on_fiber_of_epi F_G q ((quotientEquiv.{u} N.toOpenSubgroup).symm q1)
  have hgz : g • z = z := by
    apply ConcreteCategory.injective_of_mono_of_preservesPullback (F_G.map i)
    let yz : Y.obj.V := F_G.map i z
    have hcomm : (F_G.map i (g • z) : Y.obj.V) = φ g • yz :=
      ConcreteCategory.congr_hom (i.hom.comm g) z
    change (F_G.map i (g • z) : Y.obj.V) = yz
    rw [hcomm, hφg, one_smul]
  have hqx : g • ((quotientEquiv.{u} N.toOpenSubgroup).symm q1) =
      (quotientEquiv.{u} N.toOpenSubgroup).symm q1 := by
    have hq : F_G.map q (g • z) = g • F_G.map q z := ConcreteCategory.congr_hom (q.hom.comm g) z
    rw [← hz, ← hq, hgz]
  have h1 := congrArg (quotientEquiv.{u} N.toOpenSubgroup) hqx
  rw [Equiv.apply_symm_apply] at h1
  exact hN (mem_of_quotient_smul_one h1) rfl

/-- Four-way equivalence characterizing injectivity of a continuous homomorphism `φ : G →ₜ* H`
between profinite groups via closed embeddings, monomorphic embeddings into restricted objects,
and subquotients of restricted Galois objects. -/
theorem tfae_injective_res (φ : G →ₜ* H) :
    List.TFAE
      [Function.Injective φ,
        Topology.IsClosedEmbedding φ,
        ∀ X : ContAction FintypeCat.{u} G,
          ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
            Mono i,
        ∀ X : ContAction FintypeCat.{u} G, IsConnected X →
          ∃ (Y : ContAction FintypeCat.{u} H) (_ : IsGalois Y) (Z : ContAction FintypeCat.{u} G)
            (i : Z ⟶ (ContAction.res FintypeCat.{u} φ).obj Y) (q : Z ⟶ X),
            Mono i ∧ Epi q] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ProfiniteGrp.isClosedEmbedding_iff_injective φ, ← injective_iff_forall_mono_res.{u} φ,
    ← injective_iff_forall_galois_subquotient_res.{u} φ, iff_self, and_self]

/-- For a continuous homomorphism `φ : G →ₜ* H` between profinite groups, the restriction functor
`ContAction.res FintypeCat.{u} φ` is an equivalence if and only if `φ` is bijective. -/
theorem isEquivalence_res_iff_bijective (φ : G →ₜ* H) :
    (ContAction.res FintypeCat.{u} φ).IsEquivalence ↔ Function.Bijective φ := by
  constructor
  · intro _
    have hsurj := (surjective_iff_full_res.{u} φ).mpr inferInstance
    have hinj := (injective_iff_forall_mono_res.{u} φ).mpr fun X ↦
      ⟨(ContAction.res FintypeCat.{u} φ).objPreimage X,
        ((ContAction.res FintypeCat.{u} φ).objObjPreimageIso X).inv, inferInstance⟩
    exact ⟨hinj, hsurj⟩
  · intro hbij
    let e_mul : G ≃* H := MulEquiv.ofBijective φ.toMonoidHom hbij
    let e_top : G ≃ₜ* H :=
      { e_mul with
        continuous_toFun := φ.continuous
        continuous_invFun :=
          φ.continuous.continuous_symm_of_equiv_compact_to_t2 (f := e_mul.toEquiv) }
    have hiso : ContAction.res FintypeCat.{u} (e_top : G →ₜ* H) ≅
        ContAction.res FintypeCat.{u} φ :=
      ContAction.resCongr FintypeCat.{u} _ _ (by ext; rfl)
    have : (ContAction.res FintypeCat.{u} (e_top : G →ₜ* H)).IsEquivalence :=
      (ContAction.resEquiv FintypeCat.{u} e_top).isEquivalence_functor
    exact Functor.isEquivalence_of_iso hiso

end InjectivityAndEquivalenceDictionary

section TrivialityCriterion
variable {G : Type u₁} {H : Type u₂} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]

/-- A continuous homomorphism `φ : G →ₜ* H` from a topological group into a profinite group is
trivial (`φ = 1`) if and only if `φ g` acts trivially on every object of
`ContAction FintypeCat.{u} H`. -/
theorem eq_one_iff_forall_res_smul_eq (φ : G →ₜ* H) :
    φ = 1 ↔ ∀ (Y : ContAction FintypeCat.{u} H) (g : G) (y : Y.obj.V), φ g • y = y := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl Y g y
    exact one_smul H y
  · ext g
    exact eq_one_of_forall_smul_eq_univ.{u} (φ g) fun Y y ↦ h Y g y

/-- A continuous homomorphism `φ : G →ₜ* H` from a topological group into a profinite group is
trivial (`φ = 1`) if and only if `φ g` acts trivially on every connected object of
`ContAction FintypeCat.{u} H`. -/
theorem eq_one_iff_forall_isConnected_res_smul_eq (φ : G →ₜ* H) :
    φ = 1 ↔ ∀ (Y : ContAction FintypeCat.{u} H), IsConnected Y →
      ∀ (g : G) (y : Y.obj.V), φ g • y = y := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl Y _ g y
    exact one_smul H y
  · ext g
    change φ g = 1
    by_contra hg
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := φ g)) (Ne.symm hg)
    have h1 := congrArg (quotientEquiv.{u} N.toOpenSubgroup)
      (h (quotient.{u} N.toOpenSubgroup) (isConnected_quotient N.toOpenSubgroup) g
        ((quotientEquiv.{u} N.toOpenSubgroup).symm ((1 : H) : H ⧸ N.toSubgroup)))
    rw [Equiv.apply_symm_apply] at h1
    exact hN (mem_of_quotient_smul_one h1) rfl

end TrivialityCriterion

section ExactSequenceCriterion
variable {G : Type u₁} {H : Type u₂} {L : Type u₃}
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
  [TotallyDisconnectedSpace L]

/-- Exactness criterion for a sequence `G →ₜ* H →ₜ* L` of compact/profinite groups with
`ψ.comp φ = 1`: `φ.toMonoidHom.range = ψ.toMonoidHom.ker` if and only if every connected object
`Y` of `ContAction FintypeCat.{u} H` possessing a `φ(G)`-fixed point embeds monomorphically into
the restriction along `ψ` of some object `Z` of `ContAction FintypeCat.{u} L`. -/
theorem range_eq_ker_iff_forall_isConnected_mono_res (φ : G →ₜ* H) (ψ : H →ₜ* L)
    (hcomp : ψ.comp φ = 1) :
    φ.toMonoidHom.range = ψ.toMonoidHom.ker ↔
      ∀ Y : ContAction FintypeCat.{u} H, IsConnected Y →
        (∃ y : Y.obj.V, ∀ g : G, φ g • y = y) →
        ∃ (Z : ContAction FintypeCat.{u} L) (i : Y ⟶ (ContAction.res FintypeCat.{u} ψ).obj Z),
          Mono i := by
  have hrange_le_ker : φ.toMonoidHom.range ≤ ψ.toMonoidHom.ker := by
    rintro _ ⟨g, rfl⟩
    exact MonoidHom.mem_ker.mpr (DFunLike.congr_fun hcomp g)
  constructor
  · intro heq Y _ ⟨y, hy⟩
    let U : OpenSubgroup H := ⟨MulAction.stabilizer H y,
      have : ContinuousSMul H Y.obj.V := Y.property
      stabilizer_isOpen H y⟩
    have hker_le : ψ.toMonoidHom.ker ≤ U.toSubgroup := by
      rw [← heq]
      rintro _ ⟨g, rfl⟩
      exact hy g
    obtain ⟨W, hW⟩ := (ProfiniteGrp.exists_openSubgroup_comap_eq_iff_ker_le ψ U).mpr hker_le
    have : Mono (quotientMapOfComapLe.{u} (le_of_eq hW.symm)) := mono_quotientMapOfComapEq hW
    exact ⟨quotient.{u} W,
      (isoQuotientStabilizer Y y).hom ≫ quotientMapOfComapLe.{u} (le_of_eq hW.symm),
      mono_comp _ _⟩
  · intro h
    refine le_antisymm hrange_le_ker ?_
    let R : ClosedSubgroup H := ⟨φ.toMonoidHom.range, (isCompact_range φ.continuous).isClosed⟩
    have heq_inf := ProfiniteGrp.closedSubgroup_eq_sInf_open R
    change ψ.toMonoidHom.ker ≤ R.toSubgroup
    rw [heq_inf]
    refine le_sInf fun N hN ↦ ?_
    let U : OpenSubgroup H := ⟨N, hN.1⟩
    let y₀ : (quotient.{u} U).obj.V := (quotientEquiv.{u} U).symm ((1 : H) : H ⧸ U.toSubgroup)
    have hy₀ (g : G) : φ g • y₀ = y₀ := by
      apply (quotientEquiv.{u} U).injective
      rw [quotientEquiv_smul, Equiv.apply_symm_apply]
      change ((φ g * 1 : H) : H ⧸ U.toSubgroup) = ((1 : H) : H ⧸ U.toSubgroup)
      rw [mul_one, QuotientGroup.eq]
      simpa using U.toSubgroup.inv_mem (hN.2 ⟨g, rfl⟩)
    obtain ⟨Z, i, _⟩ := h (quotient.{u} U) (isConnected_quotient U) ⟨y₀, hy₀⟩
    let F_H := forget₂ (ContAction FintypeCat.{u} H) FintypeCat.{u}
    intro x hx
    have hψx : ψ x = 1 := MonoidHom.mem_ker.mp hx
    have hxy₀ : x • y₀ = y₀ := by
      apply ConcreteCategory.injective_of_mono_of_preservesPullback (F_H.map i)
      let zy₀ : Z.obj.V := F_H.map i y₀
      have hcomm : (F_H.map i (x • y₀) : Z.obj.V) = ψ x • zy₀ :=
        ConcreteCategory.congr_hom (i.hom.comm x) y₀
      change (F_H.map i (x • y₀) : Z.obj.V) = zy₀
      rw [hcomm, hψx, one_smul]
    have h1 := congrArg (quotientEquiv.{u} U) hxy₀
    rw [Equiv.apply_symm_apply] at h1
    exact mem_of_quotient_smul_one h1

end ExactSequenceCriterion

section Witnesses

private abbrev Z2Group : Type := Multiplicative (ZMod 2)

private local instance instFiniteZ2Group : Finite Z2Group :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

private local instance instTopologicalSpaceZ2Group : TopologicalSpace Z2Group := ⊥

private local instance instDiscreteTopologyZ2Group : DiscreteTopology Z2Group := ⟨rfl⟩

private local instance instIsTopologicalGroupZ2Group : IsTopologicalGroup Z2Group := ⟨⟩

private local instance instCompactSpaceZ2Group : CompactSpace Z2Group := Finite.compactSpace

private theorem one_ne_gen_z2Group : (1 : Z2Group) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by
  decide

private theorem nontrivial_z2Group : Nontrivial Z2Group :=
  ⟨1, Multiplicative.ofAdd (1 : ZMod 2), one_ne_gen_z2Group⟩

/-- Explicit `[Nontrivial]` witness of a continuous homomorphism between nontrivial profinite
groups (`Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`) whose
restriction functor on `ContAction FintypeCat.{u}` satisfies the monomorphic-embedding property
(injectivity) while failing fullness and connectedness-preservation (non-surjectivity). -/
theorem exists_nontrivial_injective_not_surjective_res :
    ∃ (G H : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Nontrivial G)
      (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H) (_ : Nontrivial H)
      (φ : G →ₜ* H),
      (∀ X : ContAction FintypeCat.{u} G,
        ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
          Mono i) ∧
        ¬ (ContAction.res FintypeCat.{u} φ).Full ∧
        ¬ PreservesIsConnected (ContAction.res FintypeCat.{u} φ) := by
  have hnt : Nontrivial Z2Group := nontrivial_z2Group
  let φ : Z2Group →ₜ* Z2Group × Z2Group := ContinuousMonoidHom.inl Z2Group Z2Group
  have hinj : Function.Injective φ := fun _ _ h ↦ congrArg Prod.fst h
  have hnsurj : ¬ Function.Surjective φ := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (1, Multiplicative.ofAdd (1 : ZMod 2))
    have h2 : (1 : Z2Group) = Multiplicative.ofAdd (1 : ZMod 2) := congrArg Prod.snd hx
    exact one_ne_gen_z2Group h2
  exact ⟨Z2Group, Z2Group × Z2Group, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, φ,
    (injective_iff_forall_mono_res.{u} φ).mp hinj,
    mt (surjective_iff_full_res.{u} φ).mpr hnsurj,
    mt (surjective_iff_preservesIsConnected_res.{u} φ).mpr hnsurj⟩

/-- Explicit `[Nontrivial]` witness of a continuous homomorphism between nontrivial profinite
groups (`Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 2)`) whose
restriction functor on `ContAction FintypeCat.{u}` is full and preserves connected objects
(surjective) while failing the monomorphic-embedding property (non-injective). -/
theorem exists_nontrivial_surjective_not_injective_res :
    ∃ (G H : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Nontrivial G)
      (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H) (_ : Nontrivial H)
      (φ : G →ₜ* H),
      (ContAction.res FintypeCat.{u} φ).Full ∧
        PreservesIsConnected (ContAction.res FintypeCat.{u} φ) ∧
        ¬ (∀ X : ContAction FintypeCat.{u} G,
          ∃ (Y : ContAction FintypeCat.{u} H) (i : X ⟶ (ContAction.res FintypeCat.{u} φ).obj Y),
            Mono i) := by
  have hnt : Nontrivial Z2Group := nontrivial_z2Group
  let φ : Z2Group × Z2Group →ₜ* Z2Group := ContinuousMonoidHom.fst Z2Group Z2Group
  have hsurj : Function.Surjective φ := fun x ↦ ⟨(x, 1), rfl⟩
  have hninj : ¬ Function.Injective φ := fun hinj ↦ by
    have heq : φ (1, Multiplicative.ofAdd (1 : ZMod 2)) = φ (1, 1) := rfl
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) = (1 : Z2Group) := congrArg Prod.snd (hinj heq)
    exact one_ne_gen_z2Group h2.symm
  exact ⟨Z2Group × Z2Group, Z2Group, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hnt, φ,
    (surjective_iff_full_res.{u} φ).mp hsurj,
    (surjective_iff_preservesIsConnected_res.{u} φ).mp hsurj,
    mt (injective_iff_forall_mono_res.{u} φ).mpr hninj⟩

/-- Explicit `[Nontrivial]` exact-sequence witness on nontrivial profinite groups
`Z2 →ₜ* Z2 × Z2 →ₜ* Z2` where neither map is trivial and the categorical exactness criterion
holds. -/
theorem exists_nontrivial_exact_res :
    ∃ (G H L : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Nontrivial G)
      (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (_ : TotallyDisconnectedSpace H) (_ : Nontrivial H)
      (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L)
      (_ : CompactSpace L) (_ : T2Space L) (_ : TotallyDisconnectedSpace L) (_ : Nontrivial L)
      (φ : G →ₜ* H) (ψ : H →ₜ* L),
      φ ≠ 1 ∧ ψ ≠ 1 ∧ ψ.comp φ = 1 ∧
        ∀ Y : ContAction FintypeCat.{u} H, IsConnected Y →
          (∃ y : Y.obj.V, ∀ g : G, φ g • y = y) →
          ∃ (Z : ContAction FintypeCat.{u} L) (i : Y ⟶ (ContAction.res FintypeCat.{u} ψ).obj Z),
            Mono i := by
  have hnt : Nontrivial Z2Group := nontrivial_z2Group
  let φ : Z2Group →ₜ* Z2Group × Z2Group := ContinuousMonoidHom.inl Z2Group Z2Group
  let ψ : Z2Group × Z2Group →ₜ* Z2Group := ContinuousMonoidHom.snd Z2Group Z2Group
  have hcomp : ψ.comp φ = 1 := by ext; rfl
  have hφ_ne : φ ≠ 1 := fun h1 ↦ by
    have hx : Multiplicative.ofAdd (1 : ZMod 2) = (1 : Z2Group) :=
      congrArg Prod.fst (DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod 2)))
    exact one_ne_gen_z2Group hx.symm
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
    have hx : Multiplicative.ofAdd (1 : ZMod 2) = (1 : Z2Group) :=
      DFunLike.congr_fun h1 (1, Multiplicative.ofAdd (1 : ZMod 2))
    exact one_ne_gen_z2Group hx.symm
  have hexact : φ.toMonoidHom.range = ψ.toMonoidHom.ker := by
    ext ⟨a, b⟩
    exact ⟨fun ⟨_, hx⟩ ↦ (congrArg Prod.snd hx).symm, fun hb ↦ ⟨a, Prod.ext rfl (hb : b = 1).symm⟩⟩
  exact ⟨Z2Group, Z2Group × Z2Group, Z2Group,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hnt,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hnt,
    φ, ψ, hφ_ne, hψ_ne, hcomp,
    (range_eq_ker_iff_forall_isConnected_mono_res.{u} φ ψ hcomp).mp hexact⟩

end Witnesses

end ContAction
