module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledLattice
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Basic
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Classification
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Conic
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.DoubleSix
public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.WeylGroup
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Bounded Families of Schemes, Weighted Projective Planes, and BAB Sharpness

Under standard Lean axioms, scheme-theoretic boundedness over a field together with the two
classical $\varepsilon = 0$
sharpness families demonstrating why a positive minimal log discrepancy bound ($\varepsilon > 0$) is
indispensable in Borisov--Alexeev--Borisov (BAB) boundedness of $\varepsilon$-lc Fano varieties:

1. **Bounded families of schemes (`\label{def:mmp-bounded-family}`,
   `\label{prop:mmp-bounded-family-basic}`)**:
   `TauCeti.AlgebraicGeometry.Scheme.IsBoundedFamily` models bounded classes of $k$-schemes via
   proper flat morphisms $f \colon \mathcal{X} \to T$ over a finite-type base $T / \mathrm{Spec}\,k$
   realizing every member as a $k$-rational fiber up to $k$-isomorphism. We prove monotonicity,
   congruence, closure under binary and finite unions (via scheme coproducts), automatic properness
   of every member, boundedness of any proper singleton class (in particular $\mathrm{Spec}\,k$,
   $\mathbb{P}^1_k$, $\mathbb{P}^n_k$), and refutation of boundedness for the universal class via
   non-properness of $\mathrm{Spec}\,k[X]$.
2. **Weighted projective planes $\mathbb{P}(1, 1, m)$ (`\label{def:mmp-weighted-proj-plane}`,
   `\label{thm:mmp-weighted-fano-unbounded}`)**: realized via `AlgebraicGeometry.Proj` of the
   $(1, 1, m)$-weighted grading on $k[X_0, X_1, X_2]$, with $\mathrm{mld} = 2/m$, volume
   $(m + 2)^2 / m$, and Cartier index $m / \gcd(m, 2)$. We prove
   $\dim_k H^0(\mathbb{P}(1, 1, m), \mathcal{O}(m + 2)) = m + 6$ for $m \ge 3$ ($10$ at $m = 1$,
   $9$ at $m = 2$), giving $\varepsilon > 0$ finiteness and uniform bounds versus $\varepsilon = 0$
   simultaneous unboundedness.
3. **Hirzebruch surfaces $\mathbb{F}_m$ and del Pezzo lattices
   (`\label{thm:mmp-hirzebruch-log-fano-sharpness}`)**: on `ruledIntersectBilinForm` and
   `delPezzoForm`, we classify smooth Fano Hirzebruch surfaces ($m \in \{0, 1\}$, $(-K)^2 = 8$) and
   smooth del Pezzo lattices ($r \le 8$, $1 \le (-K)^2 \le 9$), and prove that
   $(\mathbb{F}_m, (1 - 1/m) C_0)$ ($m \ge 1$) has $\mathrm{mld} = 1/m > 0$ and ample
   log-anticanonical pairings $-(K + B_m) \cdot C_0 = 1$, $-(K + B_m) \cdot F = 1 + 1/m$, yet
   unbounded volume $(-(K + B_m))^2 = m + 4 + 3/m$ and negative section $C_0^2 = -m$ as
   $m \to \infty$, whereas $\varepsilon \le 1/m$ leaves only finitely many surfaces with uniform
   bounds.

## Main declarations

- `Scheme.IsBoundedFamily`, `Scheme.IsBoundedFamily.mono`, `Scheme.IsBoundedFamily.isProper_of_mem`,
  `Scheme.isBoundedFamily_false`, `Scheme.isBoundedFamily_iso_singleton`,
  `Scheme.isBoundedFamily_spec`, `Scheme.isBoundedFamily_projectiveLine`,
  `Scheme.isBoundedFamily_projectiveSpace`, `Scheme.IsBoundedFamily.or`,
  `Scheme.isBoundedFamily_finset_biUnion`, `Scheme.isBoundedFamily_finset_iso`,
  `Scheme.not_isProper_spec_polynomial`, `Scheme.not_isBoundedFamily_true`,
  `Scheme.exists_isBoundedFamily_and_not_rat`.
- `weightedProjPlaneWeights`, `weightedProjPlaneGradedSubmodule`, `weightedProjPlane`,
  `weightedProjPlaneMld`, `weightedProjPlaneAnticanonicalVol`, `weightedProjPlaneCartierIndex`,
  `weightedProjPlaneAnticanonicalMonomialEquiv`,
  `finrank_weightedProjPlaneGradedSubmodule_anticanonical`,
  `finite_weightedProjPlane_of_mld_ge`, `weightedProjPlane_uniform_bounds_of_mld_ge`,
  `weightedProjPlane_unbounded_of_pos_mld`.
- `hirzebruchCanonicalClass`, `hirzebruchLogFanoBoundary`, `hirzebruchLogAnticanonical`,
  `hirzebruchLogMld`, `hirzebruch_smooth_fano_iff`, `delPezzo_anticanonical_pos_iff`,
  `finite_delPezzo_anticanonical_pos`,
  `ruledIntersectBilinForm_hirzebruchLogAnticanonical_section`,
  `ruledIntersectBilinForm_hirzebruchLogAnticanonical_fibre`,
  `ruledIntersectBilinForm_hirzebruchLogAnticanonical_self`,
  `finite_hirzebruch_of_logMld_ge`, `hirzebruch_uniform_bounds_of_logMld_ge`,
  `hirzebruch_log_fano_unbounded_of_pos_mld`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

universe u

section BoundedFamilies

/-- A class `P` of schemes over a field `k` is a **bounded family** if there exist a finite-type
`k`-scheme `T` (quasi-compact and locally of finite type over `Spec k`) and a proper flat
`k`-morphism `f : 𝒳 ⟶ T` such that every `X` satisfying `P X` is `k`-isomorphic to the fiber of
`f` over some `k`-rational point `t : Spec k ⟶ T`. -/
def Scheme.IsBoundedFamily (k : Type u) [Field k]
    (P : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop) : Prop :=
  ∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of k)))
    (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of k)))
    (f : 𝒳 ⟶ T),
    f.IsOver (Spec (.of k)) ∧
    QuasiCompact (T ↘ Spec (.of k)) ∧
    LocallyOfFiniteType (T ↘ Spec (.of k)) ∧
    IsProper f ∧
    Flat f ∧
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], P X →
      ∃ (t : Spec (.of k) ⟶ T),
        t.IsOver (Spec (.of k)) ∧
        ∃ (e : Limits.pullback f t ≅ X),
          e.hom ≫ (X ↘ Spec (.of k)) = Limits.pullback.snd f t

/-- Definitional unfolding of `Scheme.IsBoundedFamily`. -/
theorem Scheme.isBoundedFamily_def (k : Type u) [Field k]
    (P : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop) :
    Scheme.IsBoundedFamily k P =
      (∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of k))) (𝒳 : Scheme.{u})
        (_ : 𝒳.Over (Spec (.of k))) (f : 𝒳 ⟶ T),
        f.IsOver (Spec (.of k)) ∧ QuasiCompact (T ↘ Spec (.of k)) ∧
        LocallyOfFiniteType (T ↘ Spec (.of k)) ∧ IsProper f ∧ Flat f ∧
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], P X →
          ∃ (t : Spec (.of k) ⟶ T), t.IsOver (Spec (.of k)) ∧
            ∃ (e : Limits.pullback f t ≅ X),
              e.hom ≫ (X ↘ Spec (.of k)) = Limits.pullback.snd f t) := rfl

/-- Characterization of `Scheme.IsBoundedFamily` via a proper flat parametrizing family. -/
theorem Scheme.isBoundedFamily_iff (k : Type u) [Field k]
    (P : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop) :
    Scheme.IsBoundedFamily k P ↔
      ∃ (T : Scheme.{u}) (_ : T.Over (Spec (.of k))) (𝒳 : Scheme.{u})
        (_ : 𝒳.Over (Spec (.of k))) (f : 𝒳 ⟶ T),
        f.IsOver (Spec (.of k)) ∧ QuasiCompact (T ↘ Spec (.of k)) ∧
        LocallyOfFiniteType (T ↘ Spec (.of k)) ∧ IsProper f ∧ Flat f ∧
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], P X →
          ∃ (t : Spec (.of k) ⟶ T), t.IsOver (Spec (.of k)) ∧
            ∃ (e : Limits.pullback f t ≅ X),
              e.hom ≫ (X ↘ Spec (.of k)) = Limits.pullback.snd f t := Iff.rfl

/-- Boundedness is downward-closed: any subclass of a bounded family is bounded. -/
theorem Scheme.IsBoundedFamily.mono {k : Type u} [Field k]
    {P Q : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop}
    (hQ : Scheme.IsBoundedFamily k Q)
    (hsub : ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], P X → Q X) :
    Scheme.IsBoundedFamily k P := by
  obtain ⟨T, hT, 𝒳, h𝒳, f, hf_over, hqc, hlft, hprop, hflat, hfib⟩ := hQ
  exact ⟨T, hT, 𝒳, h𝒳, f, hf_over, hqc, hlft, hprop, hflat, fun X _ hX ↦ hfib X (hsub X hX)⟩

/-- Pointwise equivalent classes of `k`-schemes have the same boundedness status. -/
theorem Scheme.isBoundedFamily_congr {k : Type u} [Field k]
    {P Q : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop}
    (hiff : ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], P X ↔ Q X) :
    Scheme.IsBoundedFamily k P ↔ Scheme.IsBoundedFamily k Q :=
  ⟨fun h ↦ h.mono fun X _ hX ↦ (hiff X).mpr hX, fun h ↦ h.mono fun X _ hX ↦ (hiff X).mp hX⟩

/-- Every member of a bounded family of `k`-schemes is automatically proper over `Spec k`. -/
theorem Scheme.IsBoundedFamily.isProper_of_mem {k : Type u} [Field k]
    {P : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop}
    (hP : Scheme.IsBoundedFamily k P)
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (hX : P X) :
    IsProper (X ↘ Spec (.of k)) := by
  obtain ⟨T, _, 𝒳, _, f, _, _, _, hf_prop, _, hfib⟩ := hP
  obtain ⟨t, _, e, he⟩ := hfib X hX
  have heq : (X ↘ Spec (.of k)) = e.inv ≫ Limits.pullback.snd f t := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [heq]; infer_instance

/-- The empty class of `k`-schemes is bounded (witnessed by the identity on `Spec k`). -/
theorem Scheme.isBoundedFamily_false (k : Type u) [Field k] :
    Scheme.IsBoundedFamily k (fun _ _ ↦ False) :=
  ⟨Spec (.of k), inferInstance, Spec (.of k), inferInstance, 𝟙 (Spec (.of k)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ hX ↦ hX.elim⟩

private lemma spec_self_over_eq_id (k : Type u) [Field k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
  simp [Algebra.algebraMap_self]

/-- For any single proper `k`-scheme `X₀`, the class of `k`-schemes isomorphic to `X₀` over
`Spec k` is a bounded family (parametrized over `T = Spec k`). -/
theorem Scheme.isBoundedFamily_iso_singleton {k : Type u} [Field k]
    (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))] [IsProper (X₀ ↘ Spec (.of k))] :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ (e : X₀ ≅ X), e.hom ≫ (X ↘ Spec (.of k)) = X₀ ↘ Spec (.of k)) := by
  have hflat : Flat (X₀ ↘ Spec (.of k)) := inferInstance
  have hover : (X₀ ↘ Spec (.of k)).IsOver (Spec (.of k)) :=
    ⟨by rw [spec_self_over_eq_id, Category.comp_id]⟩
  refine ⟨Spec (.of k), inferInstance, X₀, inferInstance, X₀ ↘ Spec (.of k),
    hover, inferInstance, inferInstance, inferInstance, hflat, ?_⟩
  intro X _ ⟨e, he⟩
  refine ⟨𝟙 (Spec (.of k)), inferInstance,
    asIso (Limits.pullback.fst (X₀ ↘ Spec (.of k)) (𝟙 (Spec (.of k)))) ≪≫ e, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc, he]
  rw [Limits.pullback.condition, Category.comp_id]

/-- The `k`-isomorphism class of `Spec k` is a bounded family over `k`. -/
theorem Scheme.isBoundedFamily_spec (k : Type u) [Field k] :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ (e : Spec (.of k) ≅ X),
        e.hom ≫ (X ↘ Spec (.of k)) = Spec (.of k) ↘ Spec (.of k)) := by
  have hprop : IsProper (Spec (.of k) ↘ Spec (.of k)) := by
    rw [spec_self_over_eq_id]; infer_instance
  exact Scheme.isBoundedFamily_iso_singleton (Spec (.of k))

/-- The `k`-isomorphism class of the projective line `ℙ¹_k` is a bounded family over `k`. -/
theorem Scheme.isBoundedFamily_projectiveLine (k : Type u) [Field k] :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ (e : projectiveLine k ≅ X),
        e.hom ≫ (X ↘ Spec (.of k)) = projectiveLine k ↘ Spec (.of k)) :=
  Scheme.isBoundedFamily_iso_singleton (projectiveLine k)

/-- For every `n : ℕ`, the `k`-isomorphism class of projective `n`-space `ℙⁿ_k` is a bounded
family over `k`. -/
theorem Scheme.isBoundedFamily_projectiveSpace (k : Type u) [Field k] (n : ℕ) :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ (e : projectiveSpace k n ≅ X),
        e.hom ≫ (X ↘ Spec (.of k)) = projectiveSpace k n ↘ Spec (.of k)) :=
  Scheme.isBoundedFamily_iso_singleton (projectiveSpace k n)

private lemma locallyOfFiniteType_coprodDesc {T₁ T₂ S : Scheme.{u}}
    (g₁ : T₁ ⟶ S) (g₂ : T₂ ⟶ S) [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂] :
    LocallyOfFiniteType (coprod.desc g₁ g₂) := by
  have hloc : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
    (coprodOpenCover.{_, 0} T₁ T₂)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · simpa [coprodOpenCover] using (inferInstance : LocallyOfFiniteType g₁)
  · simpa [coprodOpenCover] using (inferInstance : LocallyOfFiniteType g₂)

private lemma flat_coprodMap {𝒳₁ 𝒳₂ T₁ T₂ : Scheme.{u}}
    (f₁ : 𝒳₁ ⟶ T₁) (f₂ : 𝒳₂ ⟶ T₂) [Flat f₁] [Flat f₂] :
    Flat (coprod.map f₁ f₂) := by
  have hloc : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u})
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{u}) (coprodOpenCover.{_, 0} 𝒳₁ 𝒳₂)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · change Flat (coprod.inl ≫ coprod.map f₁ f₂); rw [coprod.inl_map]; infer_instance
  · change Flat (coprod.inr ≫ coprod.map f₁ f₂); rw [coprod.inr_map]; infer_instance

private lemma quasiCompact_coprodDesc_spec {k : Type u} [Field k] {T₁ T₂ : Scheme.{u}}
    (g₁ : T₁ ⟶ Spec (.of k)) (g₂ : T₂ ⟶ Spec (.of k))
    [QuasiCompact g₁] [QuasiCompact g₂] :
    QuasiCompact (coprod.desc g₁ g₂) := by
  have hc₁ : CompactSpace T₁ := QuasiCompact.compactSpace_of_compactSpace g₁
  have hc₂ : CompactSpace T₂ := QuasiCompact.compactSpace_of_compactSpace g₂
  have hc : CompactSpace (T₁ ⨿ T₂ : Scheme.{u}) :=
    ⟨by simpa [(coprodMk T₁ T₂).surjective.range_eq] using
      isCompact_univ.image (coprodMk T₁ T₂).continuous⟩
  exact (quasiCompact_iff_compactSpace (coprod.desc g₁ g₂)).mpr hc

private lemma exists_coprod_fiber_iso {k : Type u} [Field k]
    {T₁ T₂ 𝒳₁ 𝒳₂ X T 𝒳 : Scheme.{u}} [X.Over (Spec (.of k))]
    (f₁ : 𝒳₁ ⟶ T₁) (f₂ : 𝒳₂ ⟶ T₂) {ιT : T ⟶ T₁ ⨿ T₂} {ι𝒳 : 𝒳 ⟶ 𝒳₁ ⨿ 𝒳₂} {f : 𝒳 ⟶ T}
    (_ : (T₁ ⨿ T₂ : Scheme.{u}).Over (Spec (.of k)))
    (hsq : IsPullback f ι𝒳 ιT (coprod.map f₁ f₂))
    {t : Spec (.of k) ⟶ T} (ht_comp : t ≫ ιT ≫ ((T₁ ⨿ T₂ : Scheme.{u}) ↘ Spec (.of k)) =
      Spec (.of k) ↘ Spec (.of k))
    (e : Limits.pullback f t ≅ X) (he : e.hom ≫ (X ↘ Spec (.of k)) = Limits.pullback.snd f t) :
    ∃ (t' : Spec (.of k) ⟶ T₁ ⨿ T₂), t'.IsOver (Spec (.of k)) ∧
      ∃ (e' : Limits.pullback (coprod.map f₁ f₂) t' ≅ X),
        e'.hom ≫ (X ↘ Spec (.of k)) = Limits.pullback.snd (coprod.map f₁ f₂) t' := by
  have hpb : IsPullback (pullback.fst f t ≫ ι𝒳) (pullback.snd f t) (coprod.map f₁ f₂) (t ≫ ιT) :=
    (IsPullback.of_hasPullback f t).paste_horiz hsq.flip
  refine ⟨t ≫ ιT, ⟨by simpa only [Category.assoc] using ht_comp⟩, hpb.isoPullback.symm ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]; exact IsPullback.isoPullback_inv_snd hpb

/-- The union of two bounded families of `k`-schemes is bounded, realized by the disjoint union
`𝒳₁ ⨿ 𝒳₂ ⟶ T₁ ⨿ T₂` of their parametrizing families. -/
theorem Scheme.IsBoundedFamily.or {k : Type u} [Field k]
    {P₁ P₂ : ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop}
    (h₁ : Scheme.IsBoundedFamily k P₁) (h₂ : Scheme.IsBoundedFamily k P₂) :
    Scheme.IsBoundedFamily k (fun X _ ↦ P₁ X ∨ P₂ X) := by
  obtain ⟨T₁, hT₁, 𝒳₁, h𝒳₁, f₁, hf₁_over, hqc₁, hlft₁, hprop₁, hflat₁, hfib₁⟩ := h₁
  obtain ⟨T₂, hT₂, 𝒳₂, h𝒳₂, f₂, hf₂_over, hqc₂, hlft₂, hprop₂, hflat₂, hfib₂⟩ := h₂
  let hT : (T₁ ⨿ T₂ : Scheme.{u}).Over (Spec (.of k)) :=
    ⟨coprod.desc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k))⟩
  let h𝒳 : (𝒳₁ ⨿ 𝒳₂ : Scheme.{u}).Over (Spec (.of k)) :=
    ⟨coprod.desc (𝒳₁ ↘ Spec (.of k)) (𝒳₂ ↘ Spec (.of k))⟩
  have hf_over : (coprod.map f₁ f₂).IsOver (Spec (.of k)) := by
    refine ⟨coprod.hom_ext ?_ ?_⟩
    · change coprod.inl ≫ coprod.map f₁ f₂ ≫ coprod.desc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)) =
        coprod.inl ≫ coprod.desc (𝒳₁ ↘ Spec (.of k)) (𝒳₂ ↘ Spec (.of k))
      rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc]; exact hf₁_over.1
    · change coprod.inr ≫ coprod.map f₁ f₂ ≫ coprod.desc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)) =
        coprod.inr ≫ coprod.desc (𝒳₁ ↘ Spec (.of k)) (𝒳₂ ↘ Spec (.of k))
      rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc]; exact hf₂_over.1
  refine ⟨T₁ ⨿ T₂, hT, 𝒳₁ ⨿ 𝒳₂, h𝒳, coprod.map f₁ f₂, hf_over,
    quasiCompact_coprodDesc_spec (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)),
    locallyOfFiniteType_coprodDesc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)),
    IsZariskiLocalAtTarget.coprodMap (P := @IsProper) f₁ f₂ hprop₁ hprop₂,
    flat_coprodMap f₁ f₂, fun X _ hX ↦ ?_⟩
  rcases hX with hX₁ | hX₂
  · obtain ⟨t₁, ht₁, e₁, he₁⟩ := hfib₁ X hX₁
    exact exists_coprod_fiber_iso f₁ f₂ hT (isPullback_inl_inl_coprodMap f₁ f₂)
      (by change t₁ ≫ coprod.inl ≫ coprod.desc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)) = _
          rw [coprod.inl_desc]; exact ht₁.1) e₁ he₁
  · obtain ⟨t₂, ht₂, e₂, he₂⟩ := hfib₂ X hX₂
    exact exists_coprod_fiber_iso f₁ f₂ hT (isPullback_inr_inr_coprodMap f₁ f₂)
      (by change t₂ ≫ coprod.inr ≫ coprod.desc (T₁ ↘ Spec (.of k)) (T₂ ↘ Spec (.of k)) = _
          rw [coprod.inr_desc]; exact ht₂.1) e₂ he₂

/-- Any finite union of bounded families of `k`-schemes is bounded. -/
theorem Scheme.isBoundedFamily_finset_biUnion {k : Type u} [Field k] {ι : Type*}
    (s : Finset ι) (P : ι → ∀ (X : Scheme.{u}), [X.Over (Spec (.of k))] → Prop)
    (hP : ∀ i ∈ s, Scheme.IsBoundedFamily k (P i)) :
    Scheme.IsBoundedFamily k (fun X _ ↦ ∃ i ∈ s, P i X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Scheme.isBoundedFamily_false k).mono fun X _ ⟨_, hi, _⟩ ↦ Finset.notMem_empty _ hi
  | insert a t ha ih =>
    exact ((hP a (Finset.mem_insert_self a t)).or
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))).mono fun X _ ⟨i, hi, hXi⟩ ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact Or.inl hXi
      · exact Or.inr ⟨i, hit, hXi⟩

/-- Any finite family of proper `k`-schemes generates a bounded family consisting of all
`k`-schemes isomorphic over `Spec k` to one of the given schemes. -/
theorem Scheme.isBoundedFamily_finset_iso {k : Type u} [Field k] {ι : Type*}
    (s : Finset ι) (F : ι → Scheme.{u})
    [∀ i, (F i).Over (Spec (.of k))] [∀ i, IsProper (F i ↘ Spec (.of k))] :
    Scheme.IsBoundedFamily k
      (fun X _ ↦ ∃ i ∈ s, ∃ (e : F i ≅ X), e.hom ≫ (X ↘ Spec (.of k)) = F i ↘ Spec (.of k)) :=
  Scheme.isBoundedFamily_finset_biUnion s
    (fun i X _ ↦ ∃ (e : F i ≅ X), e.hom ≫ (X ↘ Spec (.of k)) = F i ↘ Spec (.of k))
    (fun i _ ↦ Scheme.isBoundedFamily_iso_singleton (F i))

/-- The affine line `Spec k[X]` is not proper over `Spec k` for any field `k`: a proper integral
`k`-scheme has global sections forming a field, whereas `k[X]` is not a field. -/
theorem Scheme.not_isProper_spec_polynomial (k : Type u) [Field k] :
    ¬ IsProper (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) := by
  intro hprop
  have huc : UniversallyClosed
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) :=
    hprop.toUniversallyClosed
  have hfieldΓ : IsField Γ(Spec (.of (Polynomial k)), ⊤) :=
    AlgebraicGeometry.isField_of_universallyClosed k
      (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
  have hfieldPoly : IsField (Polynomial k) :=
    (Scheme.ΓSpecIso (.of (Polynomial k))).symm.commRingCatIsoToRingEquiv.toMulEquiv.isField hfieldΓ
  obtain ⟨q, hq⟩ := hfieldPoly.mul_inv_cancel (Polynomial.X_ne_zero (R := k))
  have hdeg : (Polynomial.X * q : Polynomial k).natDegree = 0 := by
    rw [hq, Polynomial.natDegree_one]
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq; exact zero_ne_one hq
  · rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := k)) hq0,
      Polynomial.natDegree_X] at hdeg; omega

/-- The class of all `k`-schemes is not bounded over any field `k`, witnessed by the non-proper
affine line `Spec k[X]`. -/
theorem Scheme.not_isBoundedFamily_true (k : Type u) [Field k] :
    ¬ Scheme.IsBoundedFamily k (fun _ _ ↦ True) := by
  intro h
  let hOver : (Spec (.of (Polynomial k))).Over (Spec (.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))⟩
  exact Scheme.not_isProper_spec_polynomial k
    (h.isProper_of_mem (Spec (.of (Polynomial k))) trivial)

/-- Domain-authentic positive witness over `ℚ`: the `ℚ`-isomorphism class of `ℙ¹_ℚ` is bounded. -/
theorem Scheme.isBoundedFamily_projectiveLine_rat :
    Scheme.IsBoundedFamily ℚ
      (fun X _ ↦ ∃ (e : projectiveLine ℚ ≅ X),
        e.hom ≫ (X ↘ Spec (.of ℚ)) = projectiveLine ℚ ↘ Spec (.of ℚ)) :=
  Scheme.isBoundedFamily_projectiveLine ℚ

/-- Domain-authentic positive witness over `ℚ`: the `ℚ`-isomorphism class of `ℙ²_ℚ` is bounded. -/
theorem Scheme.isBoundedFamily_projectiveSpace_two_rat :
    Scheme.IsBoundedFamily ℚ
      (fun X _ ↦ ∃ (e : projectiveSpace ℚ 2 ≅ X),
        e.hom ≫ (X ↘ Spec (.of ℚ)) = projectiveSpace ℚ 2 ↘ Spec (.of ℚ)) :=
  Scheme.isBoundedFamily_projectiveSpace ℚ 2

/-- Non-vacuity and non-tautology witness over `ℚ`: there exist both a bounded class of
`ℚ`-schemes (`ℙ²_ℚ`) and an unbounded class of `ℚ`-schemes (all `ℚ`-schemes). -/
theorem Scheme.exists_isBoundedFamily_and_not_rat :
    (∃ P : ∀ (X : Scheme.{0}), [X.Over (Spec (.of ℚ))] → Prop, Scheme.IsBoundedFamily ℚ P) ∧
    (∃ Q : ∀ (X : Scheme.{0}), [X.Over (Spec (.of ℚ))] → Prop, ¬ Scheme.IsBoundedFamily ℚ Q) :=
  ⟨⟨_, Scheme.isBoundedFamily_projectiveSpace_two_rat⟩,
   ⟨fun _ _ ↦ True, Scheme.not_isBoundedFamily_true ℚ⟩⟩

end BoundedFamilies

section WeightedProjectivePlane

/-- Weight vector `(1, 1, m)` defining the weighted projective plane `ℙ(1, 1, m)`. -/
def weightedProjPlaneWeights (m : ℕ) : Fin 3 → ℕ := ![1, 1, m]

/-- Definitional unfolding of `weightedProjPlaneWeights`. -/
theorem weightedProjPlaneWeights_def (m : ℕ) : weightedProjPlaneWeights m = ![1, 1, m] := rfl

/-- The `0`-th coordinate weight of `ℙ(1, 1, m)` is `1`. -/
@[simp, grind =] theorem weightedProjPlaneWeights_zero (m : ℕ) :
    weightedProjPlaneWeights m 0 = 1 := rfl

/-- The `1`-st coordinate weight of `ℙ(1, 1, m)` is `1`. -/
@[simp, grind =] theorem weightedProjPlaneWeights_one (m : ℕ) :
    weightedProjPlaneWeights m 1 = 1 := rfl

/-- The `2`-nd coordinate weight of `ℙ(1, 1, m)` is `m`. -/
@[simp, grind =] theorem weightedProjPlaneWeights_two (m : ℕ) :
    weightedProjPlaneWeights m 2 = m := rfl

/-- For `1 ≤ m`, every coordinate weight of `ℙ(1, 1, m)` is nonzero. -/
theorem weightedProjPlaneWeights_ne_zero {m : ℕ} (hm : 1 ≤ m) (i : Fin 3) :
    weightedProjPlaneWeights m i ≠ 0 := by
  fin_cases i
  · simp
  · simp
  · change m ≠ 0; omega

/-- Explicit weight evaluation on exponent vectors `e : Fin 3 →₀ ℕ`:
`weight (1, 1, m) e = e 0 + e 1 + m * e 2`. -/
theorem weightedProjPlane_weight_eq (m : ℕ) (e : Fin 3 →₀ ℕ) :
    Finsupp.weight (weightedProjPlaneWeights m) e = e 0 + e 1 + m * e 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Fin.sum_univ_three, smul_eq_mul, weightedProjPlaneWeights_zero,
    weightedProjPlaneWeights_one, weightedProjPlaneWeights_two, mul_one]; ring

private lemma weightedProjPlane_weight_cons (m a b c : ℕ) :
    Finsupp.weight (weightedProjPlaneWeights m) (Finsupp.equivFunOnFinite.symm ![a, b, c]) =
      a + b + m * c := by
  rw [weightedProjPlane_weight_eq]; rfl

/-- Degree-`d` weighted homogeneous piece of the homogeneous coordinate ring of `ℙ(1, 1, m)`. -/
def weightedProjPlaneGradedSubmodule (k : Type u) [CommRing k] (m : ℕ) (d : ℕ) :
    Submodule k (MvPolynomial (Fin 3) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k (weightedProjPlaneWeights m) d

/-- Definitional unfolding of `weightedProjPlaneGradedSubmodule`. -/
theorem weightedProjPlaneGradedSubmodule_def (k : Type u) [CommRing k] (m d : ℕ) :
    weightedProjPlaneGradedSubmodule k m d =
      MvPolynomial.weightedHomogeneousSubmodule k (weightedProjPlaneWeights m) d := rfl

/-- Membership in `weightedProjPlaneGradedSubmodule k m d` is weighted homogeneity of degree `d`. -/
@[simp, grind =] theorem mem_weightedProjPlaneGradedSubmodule_iff {k : Type u} [CommRing k]
    {m d : ℕ} {p : MvPolynomial (Fin 3) k} :
    p ∈ weightedProjPlaneGradedSubmodule k m d ↔
      MvPolynomial.IsWeightedHomogeneous (weightedProjPlaneWeights m) p d := Iff.rfl

/-- The `(1, 1, m)`-weighted grading equips `k[X₀, X₁, X₂]` with a `GradedAlgebra` structure. -/
noncomputable instance instGradedAlgebraWeightedProjPlane (k : Type u) [CommRing k] (m : ℕ) :
    GradedAlgebra (weightedProjPlaneGradedSubmodule k m) :=
  MvPolynomial.weightedGradedAlgebra k (weightedProjPlaneWeights m)

/-- For every `m ≥ 1` and degree `d`, the degree-`d` graded piece of `ℙ(1, 1, m)` is a finitely
generated (hence finite-dimensional over a field) `k`-module. -/
theorem finite_weightedProjPlaneGradedSubmodule (k : Type u) [CommRing k] {m : ℕ} (hm : 1 ≤ m)
    (d : ℕ) : Module.Finite k (weightedProjPlaneGradedSubmodule k m d) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg k
    (weightedProjPlaneWeights m) (weightedProjPlaneWeights_ne_zero hm) d)

/-- The weighted projective plane `ℙ(1, 1, m) = Proj k[X₀, X₁, X₂]` with weights `(1, 1, m)`. -/
noncomputable def weightedProjPlane (k : Type u) [CommRing k] (m : ℕ) : Scheme.{u} :=
  AlgebraicGeometry.Proj (weightedProjPlaneGradedSubmodule k m)

/-- Definitional unfolding of `weightedProjPlane`. -/
theorem weightedProjPlane_def (k : Type u) [CommRing k] (m : ℕ) :
    weightedProjPlane k m = AlgebraicGeometry.Proj (weightedProjPlaneGradedSubmodule k m) := rfl

/-- Minimal log discrepancy `mld(ℙ(1, 1, m)) = 2 / m` of the cyclic quotient singularity
`1/m (1, 1)` at `[0 : 0 : 1]` on `ℙ(1, 1, m)`. -/
noncomputable def weightedProjPlaneMld (m : ℕ) : ℝ := 2 / (m : ℝ)

/-- Definitional unfolding of `weightedProjPlaneMld`. -/
theorem weightedProjPlaneMld_def (m : ℕ) : weightedProjPlaneMld m = 2 / (m : ℝ) := rfl

/-- Anticanonical volume `(-K_{ℙ(1, 1, m)})² = (m + 2)² / m` of `ℙ(1, 1, m)`. -/
noncomputable def weightedProjPlaneAnticanonicalVol (m : ℕ) : ℝ := ((m : ℝ) + 2) ^ 2 / (m : ℝ)

/-- Definitional unfolding of `weightedProjPlaneAnticanonicalVol`. -/
theorem weightedProjPlaneAnticanonicalVol_def (m : ℕ) :
    weightedProjPlaneAnticanonicalVol m = ((m : ℝ) + 2) ^ 2 / (m : ℝ) := rfl

/-- Cartier index `m / gcd(m, 2)` of the canonical divisor `K_{ℙ(1, 1, m)}`. -/
def weightedProjPlaneCartierIndex (m : ℕ) : ℕ := m / Nat.gcd m 2

/-- Definitional unfolding of `weightedProjPlaneCartierIndex`. -/
theorem weightedProjPlaneCartierIndex_def (m : ℕ) :
    weightedProjPlaneCartierIndex m = m / Nat.gcd m 2 := rfl

/-- For every `m ≥ 1`, `ℙ(1, 1, m)` is klt: `0 < mld(ℙ(1, 1, m))`. -/
theorem weightedProjPlaneMld_pos {m : ℕ} (hm : 1 ≤ m) : 0 < weightedProjPlaneMld m := by
  rw [weightedProjPlaneMld_def]; have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- For every `m ≥ 1`, `mld(ℙ(1, 1, m)) ≤ 2`. -/
theorem weightedProjPlaneMld_le_two {m : ℕ} (hm : 1 ≤ m) : weightedProjPlaneMld m ≤ 2 := by
  rw [weightedProjPlaneMld_def]; have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_le_self (by norm_num) hm'

/-- Explicit Laurent expansion `(-K_{ℙ(1, 1, m)})² = m + 4 + 4 / m` for `m ≥ 1`. -/
theorem weightedProjPlaneAnticanonicalVol_eq_add {m : ℕ} (hm : 1 ≤ m) :
    weightedProjPlaneAnticanonicalVol m = (m : ℝ) + 4 + 4 / (m : ℝ) := by
  rw [weightedProjPlaneAnticanonicalVol_def]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm0]; ring

/-- For every `m ≥ 1`, `m + 4 ≤ (-K_{ℙ(1, 1, m)})²`. -/
theorem add_four_le_weightedProjPlaneAnticanonicalVol {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) + 4 ≤ weightedProjPlaneAnticanonicalVol m := by
  rw [weightedProjPlaneAnticanonicalVol_eq_add hm]
  exact le_add_of_nonneg_right (by positivity)

/-- For every `m ≥ 1`, the anticanonical volume is bounded above by `(m + 2)²`. -/
theorem weightedProjPlaneAnticanonicalVol_le_sq {m : ℕ} (hm : 1 ≤ m) :
    weightedProjPlaneAnticanonicalVol m ≤ ((m : ℝ) + 2) ^ 2 := by
  rw [weightedProjPlaneAnticanonicalVol_def]; have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_le_self (by positivity) hm'

/-- For even `m = 2n`, the Cartier index of `K_{ℙ(1, 1, 2n)}` equals `n`. -/
theorem weightedProjPlaneCartierIndex_even (n : ℕ) : weightedProjPlaneCartierIndex (2 * n) = n := by
  rw [weightedProjPlaneCartierIndex_def, Nat.gcd_comm, Nat.gcd_eq_left (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- For odd `m = 2n + 1`, the Cartier index of `K_{ℙ(1, 1, 2n + 1)}` equals `2n + 1`. -/
theorem weightedProjPlaneCartierIndex_odd (n : ℕ) :
    weightedProjPlaneCartierIndex (2 * n + 1) = 2 * n + 1 := by
  have hgcd : Nat.gcd (2 * n + 1) 2 = 1 := by
    have hcop : Nat.Coprime (2 * n + 1) 2 := by rw [Nat.coprime_comm]; exact .symm (by simp)
    exact hcop
  rw [weightedProjPlaneCartierIndex_def, hgcd, Nat.div_one]

/-- The Cartier index of `K_{ℙ(1, 1, m)}` is always at most `m`. -/
theorem weightedProjPlaneCartierIndex_le (m : ℕ) : weightedProjPlaneCartierIndex m ≤ m := by
  rw [weightedProjPlaneCartierIndex_def]; exact Nat.div_le_self m (Nat.gcd m 2)

/-- Explicit bijection between `Fin (m + 3) ⊕ Fin 3` and the monomial exponents of weighted degree
`m + 2` for `ℙ(1, 1, m)` whenever `m ≥ 3`. -/
noncomputable def weightedProjPlaneAnticanonicalMonomialEquiv (m : ℕ) (hm : 3 ≤ m) :
    Fin (m + 3) ⊕ Fin 3 ≃
      { e : Fin 3 →₀ ℕ | Finsupp.weight (weightedProjPlaneWeights m) e = m + 2 } where
  toFun
    | Sum.inl a => ⟨Finsupp.equivFunOnFinite.symm ![a.1, m + 2 - a.1, 0], by
        rw [Set.mem_ofPred_eq, weightedProjPlane_weight_cons]; omega⟩
    | Sum.inr a => ⟨Finsupp.equivFunOnFinite.symm ![a.1, 2 - a.1, 1], by
        rw [Set.mem_ofPred_eq, weightedProjPlane_weight_cons]; omega⟩
  invFun e :=
    if h2 : e.1 2 = 0 then
      Sum.inl ⟨e.1 0, by
        have hw := e.2; rw [Set.mem_ofPred_eq, weightedProjPlane_weight_eq, h2] at hw; omega⟩
    else
      Sum.inr ⟨e.1 0, by
        have hw := e.2; rw [Set.mem_ofPred_eq, weightedProjPlane_weight_eq] at hw
        have hpos : 1 ≤ e.1 2 := Nat.pos_of_ne_zero h2
        have he2 : e.1 2 = 1 := by nlinarith
        rw [he2] at hw; omega⟩
  left_inv x := by
    cases x with
    | inl a => dsimp only; split_ifs with h2; · exact congrArg Sum.inl (Fin.ext rfl)
               · exact (h2 rfl).elim
    | inr a => dsimp only; split_ifs with h2; · exact (Nat.one_ne_zero h2).elim
               · exact congrArg Sum.inr (Fin.ext rfl)
  right_inv e := by
    apply Subtype.ext; ext i
    have hw := e.2; rw [Set.mem_ofPred_eq, weightedProjPlane_weight_eq] at hw
    by_cases h2 : e.1 2 = 0
    · rw [h2, mul_zero, add_zero] at hw
      simp only [h2, ↓reduceDIte, Finsupp.coe_equivFunOnFinite_symm]
      fin_cases i
      · rfl
      · change m + 2 - e.1 0 = e.1 1; omega
      · change 0 = e.1 2; exact h2.symm
    · have hpos : 1 ≤ e.1 2 := Nat.pos_of_ne_zero h2
      have he2 : e.1 2 = 1 := by nlinarith
      simp only [h2, ↓reduceDIte, Finsupp.coe_equivFunOnFinite_symm]
      fin_cases i
      · rfl
      · change 2 - e.1 0 = e.1 1; rw [he2] at hw; omega
      · change 1 = e.1 2; exact he2.symm

private lemma finrank_weightedProjPlaneGradedSubmodule_eq_card (k : Type u) [Field k]
    {α : Type*} [Fintype α] (m d : ℕ)
    (e : α ≃ { v : Fin 3 →₀ ℕ | Finsupp.weight (weightedProjPlaneWeights m) v = d }) :
    Module.finrank k (weightedProjPlaneGradedSubmodule k m d) = Fintype.card α := by
  have heq : weightedProjPlaneGradedSubmodule k m d =
      MvPolynomial.restrictSupport k
        { v : Fin 3 →₀ ℕ | Finsupp.weight (weightedProjPlaneWeights m) v = d } :=
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported k
      (weightedProjPlaneWeights m) d
  exact Module.finrank_eq_card_basis
    (((MvPolynomial.basisRestrictSupport k
      { v : Fin 3 →₀ ℕ | Finsupp.weight (weightedProjPlaneWeights m) v = d }).reindex
      e.symm).map (LinearEquiv.ofEq _ _ heq).symm)

private lemma finrank_weightedProjPlaneGradedSubmodule_eq_filter_card (k : Type u) [Field k]
    {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    Module.finrank k (weightedProjPlaneGradedSubmodule k m d) =
      (Finset.univ.filter fun t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) ↦
        t.1.1 + t.2.1.1 + m * t.2.2.1 = d).card := by
  let s := Finset.univ.filter fun t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) ↦
    t.1.1 + t.2.1.1 + m * t.2.2.1 = d
  let e : { t // t ∈ s } ≃
      { v : Fin 3 →₀ ℕ | Finsupp.weight (weightedProjPlaneWeights m) v = d } :=
    { toFun := fun t ↦
        ⟨Finsupp.equivFunOnFinite.symm ![t.1.1.1, t.1.2.1.1, t.1.2.2.1], by
          rw [Set.mem_ofPred_eq, weightedProjPlane_weight_cons]; exact (Finset.mem_filter.mp t.2).2⟩
      invFun := fun v ↦
        have hv : v.1 0 + v.1 1 + m * v.1 2 = d := by
          simpa [Set.mem_ofPred_eq, weightedProjPlane_weight_eq] using v.2
        ⟨(⟨v.1 0, by omega⟩, ⟨v.1 1, by omega⟩,
          ⟨v.1 2, by have hle : v.1 2 ≤ m * v.1 2 := Nat.le_mul_of_pos_left _ (by omega); omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      left_inv := fun t ↦ by apply Subtype.ext; ext <;> rfl
      right_inv := fun v ↦ by apply Subtype.ext; ext i; fin_cases i <;> rfl }
  rw [finrank_weightedProjPlaneGradedSubmodule_eq_card k m d e, Fintype.card_coe]

/-- **Exact Graded Anticanonical Dimension Theorem**: for any field `k` and every `m ≥ 3`, the
graded anticanonical piece of weighted degree `m + 2` in `k[X₀, X₁, X₂]` with weights `(1, 1, m)`
has dimension `m + 6`. -/
theorem finrank_weightedProjPlaneGradedSubmodule_anticanonical (k : Type u) [Field k]
    {m : ℕ} (hm : 3 ≤ m) :
    Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) = m + 6 := by
  rw [finrank_weightedProjPlaneGradedSubmodule_eq_card k m (m + 2)
    (weightedProjPlaneAnticanonicalMonomialEquiv m hm)]
  simp only [Fintype.card_sum, Fintype.card_fin]

/-- Boundary case `m = 1` (`ℙ²_k`): the degree-`3` cubic forms in `3` variables have dimension `10`
(showing `m ≥ 3` is sharp for `m + 6`). -/
theorem finrank_weightedProjPlaneGradedSubmodule_anticanonical_one (k : Type u) [Field k] :
    Module.finrank k (weightedProjPlaneGradedSubmodule k 1 3) = 10 := by
  rw [finrank_weightedProjPlaneGradedSubmodule_eq_filter_card k (by omega) 3]; decide

/-- Boundary case `m = 2` (`ℙ(1, 1, 2)`): the weighted degree-`4` piece has dimension `9`
(showing `m ≥ 3` is sharp for `m + 6`). -/
theorem finrank_weightedProjPlaneGradedSubmodule_anticanonical_two (k : Type u) [Field k] :
    Module.finrank k (weightedProjPlaneGradedSubmodule k 2 4) = 9 := by
  rw [finrank_weightedProjPlaneGradedSubmodule_eq_filter_card k (by omega) 4]; decide

/-- For every `m ≥ 1` and every field `k`, the anticanonical graded dimension of `ℙ(1, 1, m)` is
bounded above by `m + 9`. -/
theorem finrank_weightedProjPlaneGradedSubmodule_anticanonical_le (k : Type u) [Field k]
    {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) ≤ m + 9 := by
  by_cases h3 : 3 ≤ m
  · rw [finrank_weightedProjPlaneGradedSubmodule_anticanonical k h3]; omega
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [finrank_weightedProjPlaneGradedSubmodule_anticanonical_one k]
    · rw [finrank_weightedProjPlaneGradedSubmodule_anticanonical_two k]; omega

/-- A positive lower bound `ε ≤ mld(ℙ(1, 1, m))` forces `m ≤ 2 / ε`. -/
theorem nat_cast_le_of_le_weightedProjPlaneMld {ε : ℝ} {m : ℕ} (hε : 0 < ε) (hm : 1 ≤ m)
    (hle : ε ≤ weightedProjPlaneMld m) : (m : ℝ) ≤ 2 / ε := by
  rw [weightedProjPlaneMld_def] at hle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hm'] at hle; rw [le_div_iff₀ hε]; linarith

/-- For every `ε > 0`, only finitely many weighted projective planes `ℙ(1, 1, m)` (`m ≥ 1`)
satisfy `ε ≤ mld(ℙ(1, 1, m))`. -/
theorem finite_weightedProjPlane_of_mld_ge {ε : ℝ} (hε : 0 < ε) :
    { m : ℕ | 1 ≤ m ∧ ε ≤ weightedProjPlaneMld m }.Finite :=
  (Set.finite_Iic ⌊2 / ε⌋₊).subset fun _ ⟨hm, hle⟩ ↦
    Nat.le_floor (nat_cast_le_of_le_weightedProjPlaneMld hε hm hle)

/-- For every `ε > 0`, the weighted projective planes `ℙ(1, 1, m)` (`m ≥ 1`) with
`ε ≤ mld(ℙ(1, 1, m))` enjoy explicit uniform upper bounds on anticanonical volume, Cartier index,
and anticanonical graded dimension (over every field `k`). -/
theorem weightedProjPlane_uniform_bounds_of_mld_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : ℝ) (I D : ℕ), ∀ {m : ℕ}, 1 ≤ m → ε ≤ weightedProjPlaneMld m →
      weightedProjPlaneAnticanonicalVol m ≤ V ∧
      weightedProjPlaneCartierIndex m ≤ I ∧
      ∀ (k : Type u) [Field k],
        Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) ≤ D := by
  let N : ℕ := ⌊2 / ε⌋₊
  refine ⟨((N : ℝ) + 2) ^ 2, N, N + 9, fun {m} hm hle ↦ ?_⟩
  have hmN : m ≤ N := Nat.le_floor (nat_cast_le_of_le_weightedProjPlaneMld hε hm hle)
  have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  refine ⟨(weightedProjPlaneAnticanonicalVol_le_sq hm).trans (by nlinarith),
    (weightedProjPlaneCartierIndex_le m).trans hmN, fun k _ ↦
      (finrank_weightedProjPlaneGradedSubmodule_anticanonical_le k hm).trans (by omega)⟩

/-- At `ε = 0` (`mld > 0`), the anticanonical volume of `ℙ(1, 1, m)` is unbounded. -/
theorem weightedProjPlaneAnticanonicalVol_unbounded_of_pos_mld (M : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < weightedProjPlaneMld m ∧ M < weightedProjPlaneAnticanonicalVol m := by
  let m : ℕ := max 1 (⌊M⌋₊ + 1)
  have hm : 1 ≤ m := le_max_left 1 _
  have h1 : M < (⌊M⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one M
  have h2 : (⌊M⌋₊ + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 (⌊M⌋₊ + 1)
  exact ⟨m, hm, weightedProjPlaneMld_pos hm, by
    have := add_four_le_weightedProjPlaneAnticanonicalVol hm; linarith⟩

/-- At `ε = 0` (`mld > 0`), the Cartier index of `K_{ℙ(1, 1, m)}` is unbounded. -/
theorem weightedProjPlaneCartierIndex_unbounded_of_pos_mld (M : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < weightedProjPlaneMld m ∧ M < weightedProjPlaneCartierIndex m :=
  ⟨2 * M + 1, by omega, weightedProjPlaneMld_pos (by omega), by
    rw [weightedProjPlaneCartierIndex_odd]; omega⟩

/-- At `ε = 0` (`mld > 0`), the graded anticanonical dimension of `ℙ(1, 1, m)` is unbounded over
every field `k`. -/
theorem finrank_weightedProjPlaneGradedSubmodule_unbounded_of_pos_mld (k : Type u) [Field k]
    (M : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ 0 < weightedProjPlaneMld m ∧
      M < Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) := by
  let m : ℕ := max 3 M
  have hm3 : 3 ≤ m := le_max_left 3 M
  have hMm : M ≤ m := le_max_right 3 M
  exact ⟨m, hm3, weightedProjPlaneMld_pos (by omega), by
    rw [finrank_weightedProjPlaneGradedSubmodule_anticanonical k hm3]; omega⟩

/-- **Simultaneous $\varepsilon = 0$ BAB Sharpness on $\mathbb{P}(1, 1, m)$**: for arbitrary
thresholds `V`, `I`, `D`, there exists an odd `m ≥ 3` such that `ℙ(1, 1, m)` is klt (`mld > 0`)
while simultaneously exceeding `V` in anticanonical volume, `I` in Cartier index, and `D` in
graded anticanonical dimension over every field `k`. -/
theorem weightedProjPlane_unbounded_of_pos_mld (V : ℝ) (I D : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ 0 < weightedProjPlaneMld m ∧
      V < weightedProjPlaneAnticanonicalVol m ∧
      I < weightedProjPlaneCartierIndex m ∧
      ∀ (k : Type u) [Field k],
        D < Module.finrank k (weightedProjPlaneGradedSubmodule k m (m + 2)) := by
  let n : ℕ := max 1 (max (max I D) (⌊V⌋₊ + 1))
  let m : ℕ := 2 * n + 1
  have hn1 : 1 ≤ n := le_max_left 1 _
  have hm3 : 3 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hnV : ⌊V⌋₊ + 1 ≤ n := (le_max_right _ _).trans (le_max_right 1 _)
  have hIn : I ≤ n := ((le_max_left I D).trans (le_max_left _ _)).trans (le_max_right 1 _)
  have hDn : D ≤ n := ((le_max_right I D).trans (le_max_left _ _)).trans (le_max_right 1 _)
  refine ⟨m, hm3, weightedProjPlaneMld_pos hm1, ?_, ?_, fun k _ ↦ ?_⟩
  · have hV : V < (⌊V⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one V
    have hmV : (⌊V⌋₊ + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show ⌊V⌋₊ + 1 ≤ m by omega)
    have hvol := add_four_le_weightedProjPlaneAnticanonicalVol hm1
    linarith
  · rw [weightedProjPlaneCartierIndex_odd]; omega
  · rw [finrank_weightedProjPlaneGradedSubmodule_anticanonical k hm3]; omega

end WeightedProjectivePlane

section HirzebruchAndDelPezzo

open AlgebraicGeometry.ProjectiveBundle

/-- Canonical class `K_{𝔽_m} = -2 C_0 - (m + 2) F` in the ruled surface numerical lattice
`ℤ × ℤ` of the Hirzebruch surface `𝔽_m`. -/
def hirzebruchCanonicalClass (m : ℤ) : ℤ × ℤ := (-2, -(m + 2))

/-- Definitional unfolding of `hirzebruchCanonicalClass`. -/
theorem hirzebruchCanonicalClass_def (m : ℤ) : hirzebruchCanonicalClass m = (-2, -(m + 2)) := rfl

/-- First coordinate (coefficient of `C_0`) of `K_{𝔽_m}` is `-2`. -/
@[simp, grind =] theorem hirzebruchCanonicalClass_fst (m : ℤ) :
    (hirzebruchCanonicalClass m).1 = -2 := rfl

/-- Second coordinate (coefficient of `F`) of `K_{𝔽_m}` is `-(m + 2)`. -/
@[simp, grind =] theorem hirzebruchCanonicalClass_snd (m : ℤ) :
    (hirzebruchCanonicalClass m).2 = -(m + 2) := rfl

/-- The anticanonical class `-K_{𝔽_m}` equals `2 C_0 + (m + 2) F`. -/
@[simp, grind =] theorem neg_hirzebruchCanonicalClass (m : ℤ) :
    -hirzebruchCanonicalClass m = (2, m + 2) := by ext <;> simp [hirzebruchCanonicalClass_def]

/-- Intersection number `(-K_{𝔽_m}) · C_0 = 2 - m` on the Hirzebruch surface `𝔽_m`. -/
theorem ruledIntersectBilinForm_neg_hirzebruchCanonical_section (m : ℤ) :
    ruledIntersectBilinForm m (-hirzebruchCanonicalClass m) ruledSectionClass = 2 - m := by
  simp only [neg_hirzebruchCanonicalClass, ruledIntersectBilinForm_apply, ruledSectionClass_fst,
    ruledSectionClass_snd]; ring

/-- Intersection number `(-K_{𝔽_m}) · F = 2` on the Hirzebruch surface `𝔽_m`. -/
theorem ruledIntersectBilinForm_neg_hirzebruchCanonical_fibre (m : ℤ) :
    ruledIntersectBilinForm m (-hirzebruchCanonicalClass m) ruledFibreClass = 2 := by
  simp only [neg_hirzebruchCanonicalClass, ruledIntersectBilinForm_apply, ruledFibreClass_fst,
    ruledFibreClass_snd]; ring

/-- Anticanonical self-intersection `(-K_{𝔽_m})² = 8` for every Hirzebruch surface `𝔽_m`. -/
theorem ruledIntersectBilinForm_neg_hirzebruchCanonical_self (m : ℤ) :
    ruledIntersectBilinForm m (-hirzebruchCanonicalClass m) (-hirzebruchCanonicalClass m) = 8 := by
  simp only [neg_hirzebruchCanonicalClass, ruledIntersectBilinForm_apply]; ring

/-- Canonical self-intersection `K_{𝔽_m}² = 8` for every Hirzebruch surface `𝔽_m`. -/
theorem ruledIntersectBilinForm_hirzebruchCanonical_self (m : ℤ) :
    ruledIntersectBilinForm m (hirzebruchCanonicalClass m) (hirzebruchCanonicalClass m) = 8 := by
  simp only [hirzebruchCanonicalClass_def, ruledIntersectBilinForm_apply]; ring

/-- **Smooth Fano Hirzebruch Classification**: `-K_{𝔽_m}` pairs positively with both Mori cone
generators `C_0` and `F` if and only if `m = 0` (`ℙ¹ × ℙ¹`) or `m = 1` (`Bl_p ℙ²`). -/
theorem hirzebruch_smooth_fano_iff (m : ℕ) :
    0 < ruledIntersectBilinForm (m : ℤ) (-hirzebruchCanonicalClass m) ruledSectionClass ∧
    0 < ruledIntersectBilinForm (m : ℤ) (-hirzebruchCanonicalClass m) ruledFibreClass ↔
      m = 0 ∨ m = 1 := by
  rw [ruledIntersectBilinForm_neg_hirzebruchCanonical_section,
    ruledIntersectBilinForm_neg_hirzebruchCanonical_fibre]; omega

/-- Only finitely many Hirzebruch surfaces `𝔽_m` (`m ∈ {0, 1}`) are smooth Fano. -/
theorem finite_hirzebruch_smooth_fano :
    { m : ℕ |
      0 < ruledIntersectBilinForm (m : ℤ) (-hirzebruchCanonicalClass m) ruledSectionClass ∧
      0 < ruledIntersectBilinForm (m : ℤ) (-hirzebruchCanonicalClass m) ruledFibreClass
    }.Finite :=
  (Set.toFinite ({0, 1} : Set ℕ)).subset fun m hm ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (hirzebruch_smooth_fano_iff m).mp hm

/-- Del Pezzo anticanonical degree positivity criterion: `(-K_r)² > 0` if and only if `r ≤ 8`. -/
theorem delPezzo_anticanonical_pos_iff (r : ℕ) :
    0 < delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r) ↔ r ≤ 8 := by
  rw [delPezzoForm_anticanonical_self]; omega

/-- Every smooth del Pezzo lattice (`(-K_r)² > 0`) has anticanonical degree in `{1, …, 9}`. -/
theorem delPezzo_anticanonical_degree_bounds {r : ℕ}
    (hr : 0 < delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r)) :
    1 ≤ delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r) ∧
    delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r) ≤ 9 := by
  rw [delPezzoForm_anticanonical_self] at hr ⊢; omega

/-- Only finitely many del Pezzo blowup ranks `r` (`0 ≤ r ≤ 8`) have positive anticanonical
self-intersection. -/
theorem finite_delPezzo_anticanonical_pos :
    { r : ℕ | 0 < delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r) }.Finite :=
  (Set.finite_Iic 8).subset fun r hr ↦ (delPezzo_anticanonical_pos_iff r).mp hr

/-- Pairing of the del Pezzo anticanonical class with the hyperplane class: `(-K_r) · H_r = 3`. -/
theorem delPezzo_anticanonical_hyperplane (r : ℕ) :
    delPezzoForm r (delPezzoAnticanonical r) (delPezzoHyperplane r) = 3 := by simp

/-- Pairing of the del Pezzo anticanonical class with each exceptional class `E_{r, i}`:
`(-K_r) · E_{r, i} = 1`. -/
theorem delPezzo_anticanonical_exceptional (r : ℕ) (i : Fin r) :
    delPezzoForm r (delPezzoAnticanonical r) (delPezzoExceptional r i) = 1 := by
  rw [delPezzoForm_apply, delPezzoAnticanonical_fst, delPezzoExceptional_fst]
  simp only [mul_zero, zero_sub, delPezzoAnticanonical_snd_apply, delPezzoExceptional_snd,
    neg_one_mul]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Klt log Fano boundary divisor `B_m = (1 - 1/m) C_0` on the Hirzebruch surface `𝔽_m`
(`m ≥ 1`). -/
noncomputable def hirzebruchLogFanoBoundary (m : ℕ) : ℝ × ℝ := (1 - 1 / (m : ℝ), 0)

/-- Definitional unfolding of `hirzebruchLogFanoBoundary`. -/
theorem hirzebruchLogFanoBoundary_def (m : ℕ) :
    hirzebruchLogFanoBoundary m = (1 - 1 / (m : ℝ), 0) := rfl

/-- First coordinate (coefficient of `C_0`) of `B_m` is `1 - 1 / m`. -/
@[simp, grind =] theorem hirzebruchLogFanoBoundary_fst (m : ℕ) :
    (hirzebruchLogFanoBoundary m).1 = 1 - 1 / (m : ℝ) := rfl

/-- Second coordinate (coefficient of `F`) of `B_m` is `0`. -/
@[simp, grind =] theorem hirzebruchLogFanoBoundary_snd (m : ℕ) :
    (hirzebruchLogFanoBoundary m).2 = 0 := rfl

/-- Log-anticanonical divisor class `-(K_{𝔽_m} + B_m) = (1 + 1/m) C_0 + (m + 2) F` on `𝔽_m`. -/
noncomputable def hirzebruchLogAnticanonical (m : ℕ) : ℝ × ℝ := (1 + 1 / (m : ℝ), (m : ℝ) + 2)

/-- Definitional unfolding of `hirzebruchLogAnticanonical`. -/
theorem hirzebruchLogAnticanonical_def (m : ℕ) :
    hirzebruchLogAnticanonical m = (1 + 1 / (m : ℝ), (m : ℝ) + 2) := rfl

/-- First coordinate (coefficient of `C_0`) of `-(K_{𝔽_m} + B_m)` is `1 + 1 / m`. -/
@[simp, grind =] theorem hirzebruchLogAnticanonical_fst (m : ℕ) :
    (hirzebruchLogAnticanonical m).1 = 1 + 1 / (m : ℝ) := rfl

/-- Second coordinate (coefficient of `F`) of `-(K_{𝔽_m} + B_m)` is `m + 2`. -/
@[simp, grind =] theorem hirzebruchLogAnticanonical_snd (m : ℕ) :
    (hirzebruchLogAnticanonical m).2 = (m : ℝ) + 2 := rfl

/-- Identity `-(K_{𝔽_m} + B_m) = (-K_{𝔽_m}) - B_m` in `ℝ × ℝ`. -/
theorem hirzebruchLogAnticanonical_eq_sub (m : ℕ) :
    hirzebruchLogAnticanonical m = ((2 : ℝ), (m : ℝ) + 2) - hirzebruchLogFanoBoundary m := by
  ext
  · simp only [hirzebruchLogAnticanonical_fst, Prod.fst_sub, hirzebruchLogFanoBoundary_fst]; ring
  · simp only [hirzebruchLogAnticanonical_snd, Prod.snd_sub, hirzebruchLogFanoBoundary_snd,
      sub_zero]

/-- Minimal log discrepancy `mld(𝔽_m, B_m) = 1 - (1 - 1/m) = 1/m` of `(𝔽_m, (1 - 1/m) C_0)`. -/
noncomputable def hirzebruchLogMld (m : ℕ) : ℝ := 1 / (m : ℝ)

/-- Definitional unfolding of `hirzebruchLogMld`. -/
theorem hirzebruchLogMld_def (m : ℕ) : hirzebruchLogMld m = 1 / (m : ℝ) := rfl

/-- For every `m ≥ 1`, `(𝔽_m, B_m)` is klt: `0 < mld(𝔽_m, B_m)`. -/
theorem hirzebruchLogMld_pos {m : ℕ} (hm : 1 ≤ m) : 0 < hirzebruchLogMld m := by
  rw [hirzebruchLogMld_def]; have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- The log discrepancy along `C_0` equals `1 - coeff_{C_0}(B_m)`. -/
theorem hirzebruchLogMld_add_boundary_coeff (m : ℕ) :
    hirzebruchLogMld m + (hirzebruchLogFanoBoundary m).1 = 1 := by
  rw [hirzebruchLogMld_def, hirzebruchLogFanoBoundary_fst]; ring

/-- On `𝔽_m` (`m ≥ 1`), the log-anticanonical class pairs with `C_0` to `1`. -/
theorem ruledIntersectBilinForm_hirzebruchLogAnticanonical_section {m : ℕ} (hm : 1 ≤ m) :
    ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledSectionClass = 1 := by
  simp only [ruledIntersectBilinForm_apply, hirzebruchLogAnticanonical_fst,
    hirzebruchLogAnticanonical_snd, ruledSectionClass_fst, ruledSectionClass_snd]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hm0]; ring

/-- On `𝔽_m` (`m ≥ 1`), the log-anticanonical class pairs with the fibre `F` to `1 + 1/m`. -/
theorem ruledIntersectBilinForm_hirzebruchLogAnticanonical_fibre (m : ℕ) :
    ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledFibreClass =
      1 + 1 / (m : ℝ) := by
  simp only [ruledIntersectBilinForm_apply, hirzebruchLogAnticanonical_fst,
    hirzebruchLogAnticanonical_snd, ruledFibreClass_fst, ruledFibreClass_snd]; ring

/-- On `𝔽_m` (`m ≥ 1`), the log-anticanonical self-intersection volume equals `m + 4 + 3 / m`. -/
theorem ruledIntersectBilinForm_hirzebruchLogAnticanonical_self {m : ℕ} (hm : 1 ≤ m) :
    ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m)
      (hirzebruchLogAnticanonical m) = (m : ℝ) + 4 + 3 / (m : ℝ) := by
  simp only [ruledIntersectBilinForm_apply, hirzebruchLogAnticanonical_fst,
    hirzebruchLogAnticanonical_snd]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hm0]; ring

/-- The negative section `C_0` on `𝔽_m` has self-intersection `C_0² = -m`. -/
theorem ruledIntersectBilinForm_hirzebruchSection_self (m : ℕ) :
    ruledIntersectBilinForm (m : ℤ) ruledSectionClass ruledSectionClass = -(m : ℤ) := by
  simp only [ruledIntersectBilinForm_apply, ruledSectionClass_fst, ruledSectionClass_snd]; ring

/-- For every `m ≥ 1`, `(𝔽_m, (1 - 1/m) C_0)` has positive MLD and strictly positive intersection
with both Mori cone generators `C_0` and `F` (so `-(K_{𝔽_m} + B_m)` is ample). -/
theorem hirzebruch_log_fano_ample_pairings {m : ℕ} (hm : 1 ≤ m) :
    0 < hirzebruchLogMld m ∧
    0 < ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledSectionClass ∧
    0 < ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledFibreClass := by
  refine ⟨hirzebruchLogMld_pos hm, by
    rw [ruledIntersectBilinForm_hirzebruchLogAnticanonical_section hm]; norm_num, ?_⟩
  rw [ruledIntersectBilinForm_hirzebruchLogAnticanonical_fibre]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- For every `ε > 0`, only finitely many Hirzebruch log Fano pairs `(𝔽_m, B_m)` (`m ≥ 1`) satisfy
`ε ≤ mld(𝔽_m, B_m)`. -/
theorem finite_hirzebruch_of_logMld_ge {ε : ℝ} (hε : 0 < ε) :
    { m : ℕ | 1 ≤ m ∧ ε ≤ hirzebruchLogMld m }.Finite := by
  refine (Set.finite_Iic ⌊1 / ε⌋₊).subset fun m ⟨hm, hle⟩ ↦ ?_
  rw [hirzebruchLogMld_def] at hle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hm'] at hle; exact Nat.le_floor ((le_div_iff₀ hε).mpr (by linarith))

/-- For every `ε > 0`, the Hirzebruch log Fano pairs `(𝔽_m, B_m)` (`m ≥ 1`) with
`ε ≤ mld(𝔽_m, B_m)` have uniformly bounded log-anticanonical volume above and `C_0²` bounded
below. -/
theorem hirzebruch_uniform_bounds_of_logMld_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : ℝ) (B : ℤ), ∀ {m : ℕ}, 1 ≤ m → ε ≤ hirzebruchLogMld m →
      ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m)
        (hirzebruchLogAnticanonical m) ≤ V ∧
      B ≤ ruledIntersectBilinForm (m : ℤ) ruledSectionClass ruledSectionClass := by
  let N : ℕ := ⌊1 / ε⌋₊
  refine ⟨(N : ℝ) + 7, -(N : ℤ), fun {m} hm hle ↦ ?_⟩
  rw [hirzebruchLogMld_def] at hle
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  have hmN : m ≤ N := Nat.le_floor ((le_div_iff₀ hε).mpr (by linarith))
  have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  refine ⟨?_, by rw [ruledIntersectBilinForm_hirzebruchSection_self]; omega⟩
  rw [ruledIntersectBilinForm_hirzebruchLogAnticanonical_self hm]
  have h3 : 3 / (m : ℝ) ≤ 3 := div_le_self (by norm_num) hm1; linarith

/-- **Hirzebruch $\varepsilon = 0$ klt Log Fano Sharpness**: on smooth surfaces `𝔽_m` with simple
normal crossing boundary `B_m = (1 - 1/m) C_0`, requiring only `0 < mld(𝔽_m, B_m)` yields log Fano
pairs of arbitrarily large log-anticanonical volume `(-(K + B_m))² = m + 4 + 3/m` and arbitrarily
negative section self-intersection `C_0² = -m`. -/
theorem hirzebruch_log_fano_unbounded_of_pos_mld (V : ℝ) (B : ℤ) :
    ∃ m : ℕ, 1 ≤ m ∧ 0 < hirzebruchLogMld m ∧
      0 < ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledSectionClass ∧
      0 < ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m) ruledFibreClass ∧
      V < ruledIntersectBilinForm (m : ℝ) (hirzebruchLogAnticanonical m)
        (hirzebruchLogAnticanonical m) ∧
      ruledIntersectBilinForm (m : ℤ) ruledSectionClass ruledSectionClass < B := by
  let m : ℕ := max 1 (max (⌊V⌋₊ + 1) (Int.toNat (-B) + 1))
  have hm : 1 ≤ m := le_max_left 1 _
  obtain ⟨hmld, hsec, hfib⟩ := hirzebruch_log_fano_ample_pairings hm
  refine ⟨m, hm, hmld, hsec, hfib, ?_, ?_⟩
  · rw [ruledIntersectBilinForm_hirzebruchLogAnticanonical_self hm]
    have hV : V < (⌊V⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one V
    have hmV : (⌊V⌋₊ + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _)
    have hpos : (0 : ℝ) ≤ 3 / (m : ℝ) := by positivity
    linarith
  · rw [ruledIntersectBilinForm_hirzebruchSection_self]
    have hmB : Int.toNat (-B) + 1 ≤ m := (le_max_right _ _).trans (le_max_right 1 _)
    omega

end HirzebruchAndDelPezzo

end TauCeti.AlgebraicGeometry
