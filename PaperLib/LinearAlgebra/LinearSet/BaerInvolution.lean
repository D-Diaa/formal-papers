module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Spread

/-!
# Semilinear Involutions, Baer Fixed Subgeometries, and Segre–Lunardon Spreads

This module develops the coordinate-free theory of semilinear involutions on projective spaces
`ℙ E V`, their fixed subgeometries, Lunardon's fixed-subspace lemma, and the Segre–Lunardon
Desarguesian spread construction from a skew transversal line:

1. **Semilinear involutions and fixed subgeometries (`Projectivization.fixedSubmodule`,
   `Projectivization.fixedSubgeometry`)**:
   for a non-identity field involution `σ : E ≃+* E` with fixed subfield
   `K := (σ : E →+* E).eqLocusField (RingHom.id E)` and an involutive `σ`-semilinear equivalence
   `τ : V ≃ₛₗ[σ.toRingHom] V`, we prove Galois descent without finiteness assumptions:
   `linearIndependent_fixedSubmodule_over_field`, `span_fixedSubmodule_eq_top`,
   `finrank_fixedSubmodule`, `isSubgeometry_fixedSubmodule`, and `mem_fixedSubgeometry_iff`.
2. **Lunardon's subspace lemma and fixed-subspace correspondence**:
   `finrank_inf_fixedSubmodule_le`, `finrank_inf_fixedSubmodule_eq_iff` (Lunardon Lemma 1),
   `span_inter_fixedSubgeometry_eq_iff`, the `finrank`-preserving order isomorphism
   `fixedSubspaceOrderIso`, and the projective point equivalence `fixedProjectivizationEquiv`.
3. **Segre–Lunardon Desarguesian spread from a skew transversal line**:
   in `dim_E V = 4` with a line `ℓ` skew to `ℓ^τ`, the transversal lines
   `transversalLine τ P := joinLine P (semilinearMapEquiv τ P)` intersect `fixedSubmodule σ τ` in a
   `2`-spread `segreSpread σ τ ℓ` of cardinality `|K|^2 + 1` (`isSpread_segreSpread`,
   `ncard_segreSpread`), and `ℓ` and `ℓ^τ` are the unique lines of `ℙ E V` meeting every
   `transversalLine τ P` (`transversal_lines_of_segreSpread_eq`).
4. **Concrete witnesses on `GaloisField 2 2`**:
   positive witnesses `isSubgeometry_baerGF4`, `isSpread_segreSpread_baerGF4`,
   `ncard_segreSpread_baerGF4`, and negative non-fixed line witnesses
   `map_baerSkewLineGF4_ne_self`, `finrank_inf_baerSkewLineGF4_eq_zero`.

## Main declarations

* `Projectivization.fixedSubmodule`, `Projectivization.fixedSubgeometry`,
  `Projectivization.linearIndependent_fixedSubmodule_over_field`,
  `Projectivization.span_fixedSubmodule_eq_top`, `Projectivization.finrank_fixedSubmodule`,
  `Projectivization.isSubgeometry_fixedSubmodule`, `Projectivization.mem_fixedSubgeometry_iff`
* `Projectivization.finrank_inf_fixedSubmodule_le`,
  `Projectivization.finrank_inf_fixedSubmodule_eq_iff`,
  `Projectivization.span_inter_fixedSubgeometry_eq_iff`,
  `Projectivization.fixedSubspaceOrderIso`, `Projectivization.fixedProjectivizationEquiv`
* `Projectivization.transversalLine`, `Projectivization.segreSpreadSubspace`,
  `Projectivization.segreSpread`, `Projectivization.isSpread_segreSpread`,
  `Projectivization.ncard_segreSpread`, `Projectivization.transversal_lines_of_segreSpread_eq`
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Semilinear Involutions, Fixed Submodules, and Fixed Subgeometries -/

section FixedSubgeometry

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private lemma toRingHom_ne_id_of_ne_refl {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E) :
    σ.toRingHom ≠ RingHom.id E :=
  fun h ↦ hσ_ne (RingEquiv.ext fun x ↦ DFunLike.congr_fun h x)

private lemma exists_map_ne_self {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E) :
    ∃ θ : E, σ θ ≠ θ := by
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField (toRingHom_ne_id_of_ne_refl hσ_ne)
  exact ⟨θ, fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h)⟩

private lemma span_finBasis_eq_span {K : Subfield E} (M : Submodule K V) [Module.Finite K M] :
    Submodule.span E (Set.range fun i ↦ (Module.finBasis K M i : V)) =
      Submodule.span E (M : Set V) := by
  refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact (Module.finBasis K M i).2))
    (Submodule.span_le.mpr fun x hx ↦ ?_)
  have h1 := congrArg Subtype.val ((Module.finBasis K M).sum_repr ⟨x, hx⟩).symm
  simp_rw [Submodule.coe_sum, SetLike.val_smul, Subfield.smul_def] at h1
  rw [h1]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The fixed `K`-submodule `{v : V | τ v = v}` of a `σ`-semilinear equivalence `τ`, over the
fixed subfield `K := (σ : E →+* E).eqLocusField (RingHom.id E)`. -/
def fixedSubmodule (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) V where
  carrier := {v : V | τ v = v}
  add_mem' {u v} hu hv := by change τ (u + v) = u + v; rw [map_add, hu, hv]
  zero_mem' := map_zero τ
  smul_mem' c v hv := by
    change τ ((c : E) • v) = (c : E) • v
    have hc : σ.toRingHom (c : E) = (c : E) := RingHom.mem_eqLocusField.mp c.2
    rw [τ.map_smulₛₗ, hc, hv]

/-- Definitional carrier of `Projectivization.fixedSubmodule`. -/
theorem fixedSubmodule_def (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) :
    (fixedSubmodule σ τ : Set V) = {v : V | τ v = v} := rfl

/-- Membership criterion for `Projectivization.fixedSubmodule`. -/
@[simp, grind =]
theorem mem_fixedSubmodule_iff {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {v : V} :
    v ∈ fixedSubmodule σ τ ↔ τ v = v := Iff.rfl

/-- The fixed subgeometry in `ℙ E V` determined by `fixedSubmodule σ τ`. -/
def fixedSubgeometry (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) : Set (ℙ E V) :=
  linearSet E (fixedSubmodule σ τ)

/-- Definitional unfolding of `Projectivization.fixedSubgeometry`. -/
theorem fixedSubgeometry_def (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) :
    fixedSubgeometry σ τ = linearSet E (fixedSubmodule σ τ) := rfl

/-- Any `K`-linearly independent family of vectors in `fixedSubmodule σ τ` remains `E`-linearly
independent in `V`. -/
theorem linearIndependent_fixedSubmodule_over_field {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {α : Type*} {v : α → V}
    (hv : ∀ a, v a ∈ fixedSubmodule σ τ)
    (hli : LinearIndependent ((σ : E →+* E).eqLocusField (RingHom.id E)) v) :
    LinearIndependent E v := by
  classical
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  rw [linearIndependent_iff']; intro s g hsum; by_contra hne; push Not at hne
  have hex : ∃ m, ∃ (s' : Finset α) (g' : α → E), s'.card = m ∧
      (∑ a ∈ s', g' a • v a) = 0 ∧ ∃ a ∈ s', g' a ≠ 0 := ⟨s.card, s, g, rfl, hsum, hne⟩
  set m₀ := Nat.find hex with hm₀_def
  obtain ⟨s₀, g₀, hcard₀, hsum₀, a₀, ha₀, hg₀⟩ := Nat.find_spec hex
  let g₁ : α → E := fun a ↦ (g₀ a₀)⁻¹ * g₀ a
  have hg₁_a₀ : g₁ a₀ = 1 := inv_mul_cancel₀ hg₀
  have hsum₁ : ∑ a ∈ s₀, g₁ a • v a = 0 := by
    calc ∑ a ∈ s₀, g₁ a • v a
      _ = (g₀ a₀)⁻¹ • ∑ a ∈ s₀, g₀ a • v a := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by simp [g₁, mul_smul]
      _ = 0 := by rw [hsum₀, smul_zero]
  have hsum_τ : ∑ a ∈ s₀, σ (g₁ a) • v a = 0 := by
    have h0 := congrArg τ hsum₁; rw [map_zero, map_sum] at h0
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).symm.trans h0
    rw [τ.map_smulₛₗ, mem_fixedSubmodule_iff.mp (hv a)]; rfl
  let g₂ : α → E := fun a ↦ σ (g₁ a) - g₁ a
  have hsum₂ : ∑ a ∈ s₀.erase a₀, g₂ a • v a = 0 := by
    have hsub : ∑ a ∈ s₀, g₂ a • v a = 0 := by
      simp only [g₂, sub_smul, Finset.sum_sub_distrib, hsum_τ, hsum₁, sub_self]
    rw [← Finset.add_sum_erase _ _ ha₀] at hsub; simpa [g₂, hg₁_a₀] using hsub
  have hg₂_zero : ∀ a ∈ s₀, σ (g₁ a) = g₁ a := fun a ha ↦ by
    by_cases haa₀ : a = a₀
    · subst haa₀; simp [hg₁_a₀]
    · by_contra hdiff
      have hle : m₀ ≤ (s₀.erase a₀).card := Nat.find_min' hex
        ⟨s₀.erase a₀, g₂, rfl, hsum₂, a, Finset.mem_erase.mpr ⟨haa₀, ha⟩, sub_ne_zero.mpr hdiff⟩
      have hlt : (s₀.erase a₀).card < m₀ := by
        rw [hm₀_def, ← hcard₀]; exact Finset.card_erase_lt_of_mem ha₀
      omega
  let c : α → K := fun a ↦
    if ha : a ∈ s₀ then ⟨g₁ a, RingHom.mem_eqLocusField.mpr (hg₂_zero a ha)⟩ else 0
  have hsum_K : ∑ a ∈ s₀, c a • v a = 0 := by
    rw [← hsum₁]; exact Finset.sum_congr rfl fun a ha ↦ by simp only [c, ha, dite_true]; rfl
  have hval := congrArg Subtype.val (linearIndependent_iff'.mp hli s₀ c hsum_K a₀ ha₀)
  exact one_ne_zero (by simp [c, ha₀, hg₁_a₀] at hval : (1 : E) = 0)

/-- Corollary of `linearIndependent_fixedSubmodule_over_field` for families in
`fixedSubmodule σ τ`. -/
theorem linearIndependent_coe_fixedSubmodule {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {α : Type*} {v : α → fixedSubmodule σ τ}
    (hli : LinearIndependent ((σ : E →+* E).eqLocusField (RingHom.id E)) v) :
    LinearIndependent E (fun a ↦ (v a : V)) :=
  linearIndependent_fixedSubmodule_over_field (fun a ↦ (v a).2)
    (hli.map' (fixedSubmodule σ τ).subtype (Submodule.ker_subtype _))

private lemma mem_span_fixed_pair {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ)
    {W : Submodule E V} (hW : ∀ w ∈ W, τ w ∈ W) {v : V} (hv : v ∈ W) :
    v ∈ Submodule.span E (((W.restrictScalars
        ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓ fixedSubmodule σ τ : Submodule _ V) :
      Set V) := by
  obtain ⟨θ, hθ⟩ := exists_map_ne_self hσ_ne
  let u₁ : V := v + τ v; let u₂ : V := θ • v + τ (θ • v)
  have hu₁ : u₁ ∈ (W.restrictScalars _) ⊓ fixedSubmodule σ τ :=
    ⟨W.add_mem hv (hW v hv), by change τ (v + τ v) = v + τ v; rw [map_add, hτ v, add_comm]⟩
  have hu₂ : u₂ ∈ (W.restrictScalars _) ⊓ fixedSubmodule σ τ :=
    ⟨W.add_mem (W.smul_mem θ hv) (hW _ (W.smul_mem θ hv)),
      by change τ (θ • v + τ (θ • v)) = θ • v + τ (θ • v); rw [map_add, hτ (θ • v), add_comm]⟩
  have hdiff : u₂ - σ θ • u₁ = (θ - σ θ) • v := by
    simp only [u₁, u₂, τ.map_smulₛₗ, smul_add, sub_smul]
    change (θ • v + σ θ • τ v) - (σ θ • v + σ θ • τ v) = θ • v - σ θ • v; abel
  rw [show v = (θ - σ θ)⁻¹ • (u₂ - σ θ • u₁) from by
    rw [hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hθ.symm)]]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hu₂)
    (Submodule.smul_mem _ _ (Submodule.subset_span hu₁)))

/-- Without any finiteness assumptions, `fixedSubmodule σ τ` spans `V` over `E`. -/
theorem span_fixedSubmodule_eq_top {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) :
    Submodule.span E (fixedSubmodule σ τ : Set V) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Submodule.span_mono
    (fun _ (hx : _ ∈ (⊤ : Submodule E V).restrictScalars _ ⊓ fixedSubmodule σ τ) ↦ hx.2)
    (mem_span_fixed_pair hσ_ne hτ (W := ⊤) (fun _ _ ↦ trivial) trivial)

/-- In finite dimensions, `fixedSubmodule σ τ` has `K`-dimension equal to `Module.finrank E V`. -/
theorem finrank_fixedSubmodule [FiniteDimensional E V]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) :
    Module.finrank ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ) =
      Module.finrank E V := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  have hEK : Module.finrank K E = 2 :=
    RingHom.finrank_eqLocusField_eq_two hσ (toRingHom_ne_id_of_ne_refl hσ_ne)
  let _ : Module.Finite K E := Module.finite_of_finrank_eq_succ hEK
  let _ : Module.Finite K V := Module.Finite.trans E V
  let b := Module.finBasis K (fixedSubmodule σ τ)
  have hw_li : LinearIndependent E (fun i ↦ (b i : V)) :=
    linearIndependent_coe_fixedSubmodule b.linearIndependent
  have hw_span : ⊤ ≤ Submodule.span E (Set.range fun i ↦ (b i : V)) := by
    rw [span_finBasis_eq_span, span_fixedSubmodule_eq_top hσ_ne hτ]
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hw_li hw_span), Fintype.card_fin]

/-- In finite dimensions, `fixedSubmodule σ τ` defines a `K`-subgeometry of `ℙ E V`. -/
theorem isSubgeometry_fixedSubmodule [FiniteDimensional E V]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) :
    IsSubgeometry E (fixedSubmodule σ τ) := by
  rw [isSubgeometry_iff, span_linearSet, span_fixedSubmodule_eq_top hσ_ne hτ,
    Submodule.projectivization.map_top]
  exact ⟨finrank_fixedSubmodule hσ hσ_ne hτ, rfl⟩

/-- Over any field `E`, a projective point `P` belongs to `fixedSubgeometry σ τ` if and only if
`semilinearMapEquiv τ P = P`. -/
@[grind =]
theorem mem_fixedSubgeometry_iff {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) (P : ℙ E V) :
    P ∈ fixedSubgeometry σ τ ↔ semilinearMapEquiv τ P = P := by
  induction P using ind with | h v hv =>
  rw [fixedSubgeometry_def, mem_linearSet_iff]
  constructor
  · rintro ⟨u, hu, hu0, hmk⟩
    rw [← hmk, semilinearMapEquiv_mk]
    exact (mk_eq_mk_iff' E _ _ _ hu0).mpr ⟨1, by rw [one_smul, mem_fixedSubmodule_iff.mp hu]⟩
  · intro hfix
    rw [semilinearMapEquiv_mk] at hfix
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff E (τ v) v _ hv).mp hfix
    have hc_eq : τ v = (c : E) • v := by simpa [Units.smul_def] using hc.symm
    obtain ⟨d, hd_ne⟩ : ∃ d : E, d + (c : E) * σ d ≠ 0 := by
      by_cases h1 : 1 + (c : E) = 0
      · obtain ⟨θ, hθ⟩ := exists_map_ne_self hσ_ne
        refine ⟨θ, ?_⟩
        rw [eq_neg_of_add_eq_zero_right h1, neg_one_mul, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr hθ.symm
      · exact ⟨1, by simpa only [map_one, mul_one] using h1⟩
    let u : V := d • v + τ (d • v)
    have hu_eq : u = (d + (c : E) * σ d) • v := by
      simp only [u, τ.map_smulₛₗ, hc_eq, smul_smul]
      change d • v + (σ d * (c : E)) • v = (d + (c : E) * σ d) • v
      rw [← add_smul, mul_comm (σ d) (c : E)]
    have hu0 : u ≠ 0 := hu_eq ▸ smul_ne_zero hd_ne hv
    have hu_fix : u ∈ fixedSubmodule σ τ := by
      rw [mem_fixedSubmodule_iff]; simp only [u, map_add, hτ (d • v), add_comm]
    exact ⟨u, hu_fix, hu0, (mk_eq_mk_iff' E _ _ hu0 hv).mpr ⟨d + (c : E) * σ d, hu_eq.symm⟩⟩

end FixedSubgeometry

/-! ### 2. Lunardon's Subspace Lemma and Fixed-Subspace Correspondence -/

section SubspaceCorrespondence

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

private lemma exists_linearIndependent_of_not_finite {K W : Type*} [DivisionRing K]
    [AddCommGroup W] [Module K W] (hnot : ¬ Module.Finite K W) :
    ∀ m : ℕ, ∃ v : Fin m → W, LinearIndependent K v := by
  classical
  intro m; induction m with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih
    have hne : Submodule.span K (Set.range v) ≠ ⊤ := fun htop ↦
      hnot (Module.finite_def.mpr ⟨Finset.univ.image v, by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩)
    obtain ⟨x, hx⟩ : ∃ x : W, x ∉ Submodule.span K (Set.range v) := by
      by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun z _ ↦ hall z)
    exact ⟨Fin.snoc v x, linearIndependent_finSnoc.mpr ⟨hv, hx⟩⟩

private lemma finite_inf_fixedSubmodule_of_finite {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (S : Subspace E V) [Module.Finite E S.submodule] :
    Module.Finite ((σ : E →+* E).eqLocusField (RingHom.id E))
      ↥((S.submodule.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓
        fixedSubmodule σ τ) := by
  by_contra hnot
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let W := (S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_not_finite (K := K) (W := W) hnot
    (Module.finrank E S.submodule + 1)
  have hbV : LinearIndependent K (fun i ↦ (b i : V)) :=
    hb.map' W.subtype (Submodule.ker_subtype W)
  have hwV : LinearIndependent E (fun i ↦ (b i : V)) :=
    linearIndependent_fixedSubmodule_over_field (fun i ↦ (b i).2.2) hbV
  have hw_li : LinearIndependent E (fun i ↦ (⟨(b i : V), (b i).2.1⟩ : S.submodule)) :=
    LinearIndependent.of_comp S.submodule.subtype hwV
  have hle := hw_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- **Lunardon's inequality**: for any finite-dimensional projective subspace `S : Subspace E V`,
`dim_K(S ∩ Fix(τ)) ≤ dim_E S`. -/
theorem finrank_inf_fixedSubmodule_le (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (S : Subspace E V) [Module.Finite E S.submodule] :
    Module.finrank ((σ : E →+* E).eqLocusField (RingHom.id E))
        ↥((S.submodule.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓
          fixedSubmodule σ τ) ≤
      Module.finrank E S.submodule := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let W := (S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ
  let _ : Module.Finite K W := finite_inf_fixedSubmodule_of_finite S
  let b := Module.finBasis K W
  have hw_li : LinearIndependent E (fun i ↦ (⟨(b i : V), (b i).2.1⟩ : S.submodule)) :=
    LinearIndependent.of_comp S.submodule.subtype
      (linearIndependent_fixedSubmodule_over_field (fun i ↦ (b i).2.2)
        (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)))
  simpa only [Fintype.card_fin] using hw_li.fintype_card_le_finrank

private lemma map_submodule_eq_self_iff_mem {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) (S : Subspace E V) :
    Subspace.map τ.toLinearMap τ.injective S = S ↔ ∀ v ∈ S.submodule, τ v ∈ S.submodule := by
  rw [← Subspace.submodule.injective.eq_iff, Subspace.submodule_map]
  exact ⟨fun h v hv ↦ h ▸ Submodule.mem_map_of_mem hv,
    fun h ↦ le_antisymm (by rintro _ ⟨v, hv, rfl⟩; exact h v hv) (fun v hv ↦ ⟨τ v, h v hv, hτ v⟩)⟩

private lemma map_span_fixed_le {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {A : Set V} (hA : ∀ x ∈ A, τ x = x)
    {M : Submodule E V} (hAM : Submodule.span E A ≤ M) {z : V} (hz : z ∈ Submodule.span E A) :
    τ z ∈ M := by
  refine Submodule.span_induction (p := fun w _ ↦ τ w ∈ M) ?_ ?_ ?_ ?_ hz
  · intro x hx; rw [hA x hx]; exact hAM (Submodule.subset_span hx)
  · rw [map_zero]; exact M.zero_mem
  · intro x y _ _ hx hy; rw [map_add]; exact M.add_mem hx hy
  · intro c x _ hx; rw [τ.map_smulₛₗ]; exact M.smul_mem _ hx

private lemma span_inf_fixedSubmodule_eq_of_map_eq {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {S : Subspace E V}
    (hS : Subspace.map τ.toLinearMap τ.injective S = S) :
    Submodule.span E (((S.submodule.restrictScalars
        ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓ fixedSubmodule σ τ : Submodule _ V)
          : Set V) =
      S.submodule :=
  le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1)
    (fun _ hv ↦ mem_span_fixed_pair hσ_ne hτ ((map_submodule_eq_self_iff_mem hτ S).mp hS) hv)

/-- **Lunardon's subspace lemma (dimension form)**: for a finite-dimensional projective subspace
`S`, `dim_K(S ∩ Fix(τ)) = dim_E S` if and only if `S` is `τ`-invariant. -/
theorem finrank_inf_fixedSubmodule_eq_iff
    {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ)
    (S : Subspace E V) [Module.Finite E S.submodule] :
    Module.finrank ((σ : E →+* E).eqLocusField (RingHom.id E))
        ↥((S.submodule.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓
          fixedSubmodule σ τ) =
      Module.finrank E S.submodule ↔
        Subspace.map τ.toLinearMap τ.injective S = S := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let W := (S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ
  let _ : Module.Finite K W := finite_inf_fixedSubmodule_of_finite S
  let b := Module.finBasis K W
  let w : Fin (Module.finrank K W) → S.submodule := fun i ↦ ⟨(b i : V), (b i).2.1⟩
  have hw_li : LinearIndependent E w :=
    LinearIndependent.of_comp S.submodule.subtype
      (linearIndependent_fixedSubmodule_over_field (fun i ↦ (b i).2.2)
        (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)))
  constructor
  · intro heq
    have hsp : Submodule.span E (Set.range w) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hw_li, Fintype.card_fin, heq])
    have hsp_V : Submodule.span E (W : Set V) = S.submodule := by
      refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) fun v hv ↦ ?_
      have hmap := Submodule.mem_map_of_mem (f := S.submodule.subtype) (hsp ▸ trivial :
        (⟨v, hv⟩ : S.submodule) ∈ Submodule.span E (Set.range w))
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact (b i).2) hmap
    exact (map_submodule_eq_self_iff_mem hτ S).mpr fun v hv ↦
      map_span_fixed_le (A := (W : Set V)) (fun _ hx ↦ mem_fixedSubmodule_iff.mp hx.2)
        (Submodule.span_le.mpr fun _ hx ↦ hx.1) (hsp_V ▸ hv)
  · intro hS
    have hmap_sp : (Submodule.span E (Set.range w)).map S.submodule.subtype = S.submodule := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact (span_finBasis_eq_span W).trans (span_inf_fixedSubmodule_eq_of_map_eq hσ_ne hτ hS)
    have hw_sp : ⊤ ≤ Submodule.span E (Set.range w) := fun ⟨v, hv⟩ _ ↦ by
      obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp (hmap_sp ▸ hv)
      exact (Subtype.ext huv : u = ⟨v, hv⟩) ▸ hu
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hw_li hw_sp), Fintype.card_fin]

/-- **Lunardon's subspace lemma (span form)**: without finiteness assumptions, a projective
subspace `S` is spanned by its intersection with `fixedSubgeometry σ τ` if and only if `S` is
`τ`-invariant. -/
theorem span_inter_fixedSubgeometry_eq_iff
    {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) (S : Subspace E V) :
    Subspace.span ((S : Set (ℙ E V)) ∩ fixedSubgeometry σ τ) = S ↔
      Subspace.map τ.toLinearMap τ.injective S = S := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  rw [fixedSubgeometry_def, linearSet_inter_subspace, span_linearSet]
  let W := (S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ
  constructor
  · intro hsp
    have hsp_V : Submodule.span E (W : Set V) = S.submodule := by
      have h1 := congrArg Subspace.submodule hsp; rwa [Subspace.submodule.apply_symm_apply] at h1
    exact (map_submodule_eq_self_iff_mem hτ S).mpr fun v hv ↦
      map_span_fixed_le (A := (W : Set V)) (fun _ hx ↦ mem_fixedSubmodule_iff.mp hx.2)
        (Submodule.span_le.mpr fun _ hx ↦ hx.1) (hsp_V ▸ hv)
  · intro hS
    apply Subspace.submodule.injective; rw [Subspace.submodule.apply_symm_apply]
    exact span_inf_fixedSubmodule_eq_of_map_eq hσ_ne hτ hS

private lemma span_map_subtype_inf_fixedSubmodule {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V}
    (W : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)) :
    (Submodule.span E ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) :
        Set V)).restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E)) ⊓
        fixedSubmodule σ τ =
      W.map (fixedSubmodule σ τ).subtype := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let W' : Submodule K V := W.map (fixedSubmodule σ τ).subtype
  have hW'_le : W' ≤ fixedSubmodule σ τ := fun _ ⟨u, _, hu⟩ ↦ hu ▸ u.2
  refine le_antisymm ?_ (le_inf (fun _ hx ↦ Submodule.subset_span hx) hW'_le)
  rintro x ⟨hx_sp, hx_fix⟩
  change x ∈ Submodule.span E (W' : Set V) at hx_sp
  obtain ⟨f, s, hs, _, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hx_sp
  let M : Submodule K V := Submodule.span K (s : Set V)
  have hM_le : M ≤ W' := Submodule.span_le.mpr hs
  let _ : Module.Finite K M := Module.Finite.span_of_finite K (Finset.finite_toSet s)
  let b := Module.finBasis K M
  have hx_M_sp : (∑ y ∈ s, f y • y) ∈ Submodule.span E (Set.range fun i ↦ (b i : V)) := by
    rw [span_finBasis_eq_span M]
    exact Submodule.sum_mem _ fun y hy ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hy))
  obtain ⟨c, hc⟩ := (Fintype.range_linearCombination E (fun i ↦ (b i : V))).symm ▸ hx_M_sp
  have hx_sum : (∑ y ∈ s, f y • y) = ∑ i, c i • (b i : V) := by
    simpa [Fintype.linearCombination_apply] using hc.symm
  have hτ_sum : (∑ y ∈ s, f y • y) = ∑ i, σ (c i) • (b i : V) := by
    have h0 := congrArg τ hx_sum; rw [mem_fixedSubmodule_iff.mp hx_fix, map_sum] at h0
    refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [τ.map_smulₛₗ, mem_fixedSubmodule_iff.mp (hW'_le (hM_le (b i).2))]; rfl
  have hdiff : ∑ i, (σ (c i) - c i) • (b i : V) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hτ_sum, ← hx_sum, sub_self]
  have hli : LinearIndependent E (fun i ↦ (b i : V)) :=
    linearIndependent_fixedSubmodule_over_field (fun i ↦ hW'_le (hM_le (b i).2))
      (b.linearIndependent.map' M.subtype (Submodule.ker_subtype M))
  have hc_fix : ∀ i, σ (c i) = c i := fun i ↦
    sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun i ↦ σ (c i) - c i) hdiff i)
  exact hM_le (hx_sum ▸ Submodule.sum_mem _ fun i _ ↦
    M.smul_mem ⟨c i, RingHom.mem_eqLocusField.mpr (hc_fix i)⟩ (b i).2)

/-- Order isomorphism between `K`-submodules of `fixedSubmodule σ τ` and `τ`-invariant projective
subspaces of `ℙ E V`. -/
noncomputable def fixedSubspaceOrderIso
    (σ : E ≃+* E) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (hτ : Function.Involutive τ) :
    Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ) ≃o
      {S : Subspace E V // Subspace.map τ.toLinearMap τ.injective S = S} where
  toFun W :=
    ⟨(Submodule.span E
        ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V)).projectivization,
      by
        rw [← Subspace.submodule.injective.eq_iff, Subspace.submodule_map,
          Subspace.submodule.apply_symm_apply]
        have hτ_in : ∀ v ∈ Submodule.span E
            ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V),
            τ v ∈ Submodule.span E
              ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V) :=
          fun v hv ↦ map_span_fixed_le
            (A := ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V))
            (by rintro _ ⟨u, _, rfl⟩; exact mem_fixedSubmodule_iff.mp u.2) le_rfl hv
        exact le_antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hτ_in v hv)
          (fun v hv ↦ ⟨τ v, hτ_in v hv, hτ v⟩)⟩
  invFun S :=
    ((S.1.submodule.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓
      fixedSubmodule σ τ).comap (fixedSubmodule σ τ).subtype
  left_inv W := by
    apply Submodule.map_injective_of_injective (fixedSubmodule σ τ).injective_subtype
    dsimp only
    rw [Subspace.submodule.apply_symm_apply, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr inf_le_right]
    exact span_map_subtype_inf_fixedSubmodule W
  right_inv S := by
    apply Subtype.ext; apply Subspace.submodule.injective
    dsimp only
    rw [Subspace.submodule.apply_symm_apply, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr inf_le_right]
    exact span_inf_fixedSubmodule_eq_of_map_eq hσ_ne hτ S.2
  map_rel_iff' {W₁ W₂} := by
    constructor
    · intro hle u hu
      have h1 : Submodule.projectivization (Submodule.span E
          ((W₁.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V)) ≤
        Submodule.projectivization (Submodule.span E
          ((W₂.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V)) := hle
      rw [Submodule.projectivization.map_rel_iff] at h1
      have hu_mem : (u : V) ∈
          (Submodule.span E ((W₂.map (fixedSubmodule σ τ).subtype : Submodule _ V) :
            Set V)).restrictScalars _ ⊓ fixedSubmodule σ τ :=
        ⟨h1 (Submodule.subset_span ⟨u, hu, rfl⟩), u.2⟩
      rw [span_map_subtype_inf_fixedSubmodule W₂] at hu_mem
      obtain ⟨w, hw, hwu⟩ := hu_mem; exact Subtype.ext hwu ▸ hw
    · intro hle
      change Submodule.projectivization _ ≤ Submodule.projectivization _
      rw [Submodule.projectivization.map_rel_iff]
      exact Submodule.span_mono (Set.image_mono hle)

/-- Underlying `E`-submodule of `fixedSubspaceOrderIso σ hσ_ne τ hτ W`. -/
@[grind =]
theorem submodule_fixedSubspaceOrderIso_apply
    (σ : E ≃+* E) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (hτ : Function.Involutive τ)
    (W : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)) :
    (fixedSubspaceOrderIso σ hσ_ne τ hτ W).1.submodule =
      Submodule.span E ((W.map (fixedSubmodule σ τ).subtype : Submodule _ V) : Set V) :=
  Subspace.submodule.apply_symm_apply _

/-- Evaluation formula for `(fixedSubspaceOrderIso σ hσ_ne τ hτ).symm`. -/
@[grind =]
theorem fixedSubspaceOrderIso_symm_apply
    (σ : E ≃+* E) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (hτ : Function.Involutive τ)
    (S : {S : Subspace E V // Subspace.map τ.toLinearMap τ.injective S = S}) :
    (fixedSubspaceOrderIso σ hσ_ne τ hτ).symm S =
      ((S.1.submodule.restrictScalars ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓
        fixedSubmodule σ τ).comap (fixedSubmodule σ τ).subtype := rfl

/-- `fixedSubspaceOrderIso` preserves and reflects finite-dimensionality. -/
theorem finite_fixedSubspaceOrderIso_iff
    (σ : E ≃+* E) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (hτ : Function.Involutive τ)
    (W : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)) :
    Module.Finite ((σ : E →+* E).eqLocusField (RingHom.id E)) W ↔
      Module.Finite E (fixedSubspaceOrderIso σ hσ_ne τ hτ W).1.submodule := by
  classical
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let S := (fixedSubspaceOrderIso σ hσ_ne τ hτ W).1
  have hW_eq : W = ((S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ).comap
      (fixedSubmodule σ τ).subtype := by
    rw [← fixedSubspaceOrderIso_symm_apply σ hσ_ne τ hτ
      ⟨S, (fixedSubspaceOrderIso σ hσ_ne τ hτ W).2⟩]
    exact ((fixedSubspaceOrderIso σ hσ_ne τ hτ).symm_apply_apply W).symm
  constructor
  · intro _
    let b := Module.finBasis K W
    let w : Fin (Module.finrank K W) → S.submodule := fun i ↦ ⟨(b i : V), by
      rw [submodule_fixedSubspaceOrderIso_apply]; exact Submodule.subset_span ⟨b i, (b i).2, rfl⟩⟩
    have hsp_V : Submodule.span E (Set.range fun i ↦ ((b i : fixedSubmodule σ τ) : V)) =
        S.submodule := by
      rw [submodule_fixedSubspaceOrderIso_apply]
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸
        Submodule.subset_span ⟨b i, (b i).2, rfl⟩) (Submodule.span_le.mpr ?_)
      rintro _ ⟨u, hu, rfl⟩
      have h1 := congrArg (fun z : W ↦ ((z : fixedSubmodule σ τ) : V)) (b.sum_repr ⟨u, hu⟩).symm
      simp_rw [Submodule.coe_sum, SetLike.val_smul, Subfield.smul_def] at h1
      change (u : V) ∈ _; rw [h1]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have htop : Submodule.span E (Set.range w) = ⊤ :=
      Submodule.map_injective_of_injective S.submodule.injective_subtype
        (by rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
            exact hsp_V)
    change Module.Finite E S.submodule
    exact Module.finite_def.mpr ⟨Finset.univ.image w, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
  · intro _
    let _ : Module.Finite K ↥((S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ) :=
      finite_inf_fixedSubmodule_of_finite S
    let e : W ≃ₗ[K] ↥((S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ) :=
      (Submodule.equivMapOfInjective (fixedSubmodule σ τ).subtype
        (fixedSubmodule σ τ).injective_subtype W).trans
        (LinearEquiv.ofEq _ _ (by
          rw [hW_eq, Submodule.map_comap_eq, Submodule.range_subtype,
            inf_eq_right.mpr inf_le_right]))
    exact Module.Finite.equiv e.symm

/-- `fixedSubspaceOrderIso` preserves vector-space `Module.finrank` unconditionally. -/
theorem finrank_fixedSubspaceOrderIso
    (σ : E ≃+* E) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (hτ : Function.Involutive τ)
    (W : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)) :
    Module.finrank ((σ : E →+* E).eqLocusField (RingHom.id E)) W =
      Module.finrank E (fixedSubspaceOrderIso σ hσ_ne τ hτ W).1.submodule := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  let S := (fixedSubspaceOrderIso σ hσ_ne τ hτ W).1
  by_cases hfin : Module.Finite K W
  · have hfinS : Module.Finite E S.submodule :=
      (finite_fixedSubspaceOrderIso_iff σ hσ_ne τ hτ W).mp hfin
    have hinf_eq : W.map (fixedSubmodule σ τ).subtype =
        (S.submodule.restrictScalars K) ⊓ fixedSubmodule σ τ := by
      have hsymm := (fixedSubspaceOrderIso σ hσ_ne τ hτ).symm_apply_apply W
      rw [fixedSubspaceOrderIso_symm_apply] at hsymm
      conv_lhs => rw [← hsymm]
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_right]
    have hdim_W := (Submodule.equivMapOfInjective (fixedSubmodule σ τ).subtype
      (fixedSubmodule σ τ).injective_subtype W).finrank_eq
    rw [hdim_W, hinf_eq]
    exact (finrank_inf_fixedSubmodule_eq_iff hσ_ne hτ S).mpr
      (fixedSubspaceOrderIso σ hσ_ne τ hτ W).2
  · have hnot : ¬ Module.Finite E S.submodule :=
      fun h ↦ hfin ((finite_fixedSubspaceOrderIso_iff σ hσ_ne τ hτ W).mpr h)
    let _ : Module.Free K W := Module.Free.of_divisionRing K W
    let _ : Module.Free E S.submodule := Module.Free.of_divisionRing E S.submodule
    rw [Module.finrank_of_not_finite hfin, Module.finrank_of_not_finite hnot]

/-- Canonical point equivalence `ℙ K (fixedSubmodule σ τ) ≃ fixedSubgeometry σ τ`. -/
noncomputable def fixedProjectivizationEquiv
    (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) :
    ℙ ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ) ≃
      fixedSubgeometry σ τ where
  toFun P := ⟨mk E (P.rep : V) (Subtype.coe_injective.ne P.rep_ne_zero),
    ⟨(P.rep : V), P.rep.2, Subtype.coe_injective.ne P.rep_ne_zero, rfl⟩⟩
  invFun P :=
    let hP := mem_linearSet_iff.mp P.2
    mk ((σ : E →+* E).eqLocusField (RingHom.id E))
      ⟨Classical.choose hP, (Classical.choose_spec hP).1⟩
      (fun h ↦ (Classical.choose_spec hP).2.choose (congrArg Subtype.val h))
  left_inv P := by
    let K := (σ : E →+* E).eqLocusField (RingHom.id E)
    let x : V := (P.rep : V)
    have hx : x ≠ 0 := Subtype.coe_injective.ne P.rep_ne_zero
    let hP := mem_linearSet_iff.mp (⟨x, P.rep.2, hx, rfl⟩ : mk E x hx ∈ fixedSubgeometry σ τ)
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff E (Classical.choose hP) x
      (Classical.choose_spec hP).2.choose hx).mp (Classical.choose_spec hP).2.choose_spec
    have hc_fix : σ (c : E) = (c : E) := by
      have hτ_eq := congrArg τ hc
      have hσc : σ.toRingHom (c : E) = σ (c : E) := rfl
      rw [Units.smul_def, τ.map_smulₛₗ, mem_fixedSubmodule_iff.mp (Classical.choose_spec hP).1,
        mem_fixedSubmodule_iff.mp P.rep.2, hσc] at hτ_eq
      rw [← hc, Units.smul_def] at hτ_eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hτ_eq, sub_self])).resolve_right hx)
    let cK : Kˣ := Units.mk0 ⟨(c : E), RingHom.mem_eqLocusField.mpr hc_fix⟩
      (fun h ↦ c.ne_zero (congrArg Subtype.val h))
    conv_rhs => rw [← P.mk_rep]
    change mk K ⟨Classical.choose hP, (Classical.choose_spec hP).1⟩
        (fun h ↦ (Classical.choose_spec hP).2.choose (congrArg Subtype.val h)) =
      mk K P.rep P.rep_ne_zero
    exact (mk_eq_mk_iff K _ P.rep _ P.rep_ne_zero).mpr
      ⟨cK, Subtype.ext ((rfl : (cK • P.rep : V) = (c : E) • x).trans hc)⟩
  right_inv P := by
    apply Subtype.ext; let K := (σ : E →+* E).eqLocusField (RingHom.id E)
    let hP := mem_linearSet_iff.mp P.2
    let uK : fixedSubmodule σ τ := ⟨Classical.choose hP, (Classical.choose_spec hP).1⟩
    have huK : uK ≠ 0 := fun h ↦ (Classical.choose_spec hP).2.choose (congrArg Subtype.val h)
    obtain ⟨cK, hcK⟩ := exists_smul_eq_mk_rep K uK huK
    exact ((mk_eq_mk_iff' E _ _ (Subtype.coe_injective.ne (mk K uK huK).rep_ne_zero)
      (Classical.choose_spec hP).2.choose).mpr
      ⟨((cK : _) : E), congrArg Subtype.val hcK⟩).trans (Classical.choose_spec hP).2.choose_spec

/-- Pointwise evaluation of `fixedProjectivizationEquiv` on `mk K u hu`. -/
@[grind =]
theorem coe_fixedProjectivizationEquiv_mk (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (u : fixedSubmodule σ τ) (hu : u ≠ 0) :
    (fixedProjectivizationEquiv σ τ
        (mk ((σ : E →+* E).eqLocusField (RingHom.id E)) u hu) : ℙ E V) =
      mk E (u : V) (Subtype.coe_injective.ne hu) := by
  dsimp only [fixedProjectivizationEquiv]
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ((σ : E →+* E).eqLocusField (RingHom.id E)) u hu
  exact (mk_eq_mk_iff' E _ _ _ (Subtype.coe_injective.ne hu)).mpr
    ⟨((c : _) : E), congrArg Subtype.val hc⟩

end SubspaceCorrespondence

/-! ### 3. Segre–Lunardon Desarguesian Spread from a Skew Transversal Line -/

section SegreSpread

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

/-- The transversal projective subspace `P ∨ τ(P)` joining a point `P` and its image under `τ`. -/
def transversalLine {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) : Subspace E V :=
  joinLine P (semilinearMapEquiv τ P)

/-- Definitional unfolding of `Projectivization.transversalLine`. -/
theorem transversalLine_def {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) :
    transversalLine τ P = joinLine P (semilinearMapEquiv τ P) := rfl

/-- `P` lies on `transversalLine τ P`. -/
@[simp]
theorem mem_transversalLine_self {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) : P ∈ transversalLine τ P :=
  mem_joinLine_left P (semilinearMapEquiv τ P)

/-- `semilinearMapEquiv τ P` lies on `transversalLine τ P`. -/
theorem mem_transversalLine_map {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) : semilinearMapEquiv τ P ∈ transversalLine τ P :=
  mem_joinLine_right P (semilinearMapEquiv τ P)

/-- `Projectivization.map τ.toLinearMap τ.injective P` lies on `transversalLine τ P`. -/
@[simp]
theorem mem_transversalLine_map_apply {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) :
    Projectivization.map τ.toLinearMap τ.injective P ∈ transversalLine τ P :=
  mem_transversalLine_map τ P

/-- Underlying `E`-submodule of `transversalLine τ P`. -/
@[simp, grind =]
theorem submodule_transversalLine {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) :
    (transversalLine τ P).submodule = P.submodule ⊔ (semilinearMapEquiv τ P).submodule := by
  rw [transversalLine_def, submodule_joinLine]

/-- `transversalLine τ P` has `E`-dimension `2` if and only if `P ≠ semilinearMapEquiv τ P`. -/
theorem finrank_transversalLine_eq_two_iff {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (P : ℙ E V) :
    Module.finrank E (transversalLine τ P).submodule = 2 ↔ P ≠ semilinearMapEquiv τ P :=
  finrank_submodule_joinLine_eq_two_iff

/-- When `ℓ` is disjoint from `ℓ^τ`, every point `P ∈ ℓ` gives a `2`-dimensional transversal line
`transversalLine τ P`. -/
theorem finrank_transversalLine_of_mem {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : V ≃ₛₗ[σ] V} {ℓ : Subspace E V}
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {P : ℙ E V} (hP : P ∈ ℓ) :
    Module.finrank E (transversalLine τ P).submodule = 2 := by
  rw [finrank_transversalLine_eq_two_iff]
  intro heq
  have hmem : semilinearMapEquiv τ P ∈ Subspace.map τ.toLinearMap τ.injective ℓ := by
    rw [semilinearMapEquiv_apply, Subspace.mem_map_iff]; exact ⟨P, hP, rfl⟩
  have hinter : ((ℓ : Set (ℙ E V)) ∩ Subspace.map τ.toLinearMap τ.injective ℓ).Nonempty :=
    ⟨P, hP, heq ▸ hmem⟩
  rw [Subspace.nonempty_inter_iff_inf_ne_bot, ne_eq, Subspace.inf_eq_bot_iff_disjoint_submodule]
    at hinter
  exact hinter hdisj

/-- Every `transversalLine τ P` is `τ`-invariant when `τ` is involutive. -/
theorem map_transversalLine_eq_self {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : V ≃ₛₗ[σ] V} (hτ : Function.Involutive τ) (P : ℙ E V) :
    Subspace.map τ.toLinearMap τ.injective (transversalLine τ P) = transversalLine τ P := by
  apply Subspace.submodule.injective
  simp only [Subspace.submodule_map, submodule_transversalLine, Submodule.map_sup,
    semilinearMapEquiv_apply, Projectivization.submodule_map]
  have hmap2 : (P.submodule.map τ.toLinearMap).map τ.toLinearMap = P.submodule := by
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨u, hu, huw⟩, hwv⟩ ↦ (hwv ▸ huw ▸ hτ u) ▸ hu,
      fun hv ↦ ⟨τ v, ⟨v, hv, rfl⟩, hτ v⟩⟩
  rw [hmap2, sup_comm]

private lemma linearIndependent_map_pair {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) {u v : V} (hli : LinearIndependent E ![u, v]) :
    LinearIndependent E ![τ u, τ v] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have h0' := congrArg τ.symm hc; rw [map_zero, map_sum] at h0'
  have h0 : ∑ j : Fin 2, σ' (c j) • ![u, v] j = 0 := τ.injective <| by
    have hsum : ∑ j : Fin 2, τ.symm (c j • ![τ u, τ v] j) = ∑ j : Fin 2, σ' (c j) • ![u, v] j :=
      Finset.sum_congr rfl fun j _ ↦ by fin_cases j <;> simp [τ.symm.map_smulₛₗ]
    rw [← hsum, h0', map_zero]
  simpa [RingHomInvPair.comp_apply_eq₂] using congrArg σ (hli (fun j ↦ σ' (c j)) h0 i)

/-- Distinct points `P ≠ Q` on `ℓ` (skew to `ℓ^τ`) yield disjoint transversal lines. -/
theorem disjoint_transversalLine_of_ne {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : V ≃ₛₗ[σ] V} {ℓ : Subspace E V}
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {P Q : ℙ E V} (hP : P ∈ ℓ) (hQ : Q ∈ ℓ) (hPQ : P ≠ Q) :
    Disjoint (transversalLine τ P).submodule (transversalLine τ Q).submodule := by
  induction P using ind with | h p hp =>
  induction Q using ind with | h q hq =>
  have hp_sub : p ∈ ℓ.submodule := (Subspace.mem_submodule_iff ℓ hp).mpr hP
  have hq_sub : q ∈ ℓ.submodule := (Subspace.mem_submodule_iff ℓ hq).mpr hQ
  have hli_pq : LinearIndependent E ![p, q] := by
    rw [← independent_mk_iff_LinearIndependent hp hq, independent_pair_iff_ne]; exact hPQ
  have hli_τ := linearIndependent_map_pair τ hli_pq
  rw [Submodule.disjoint_def]; intro x hxP hxQ
  rw [submodule_transversalLine, semilinearMapEquiv_mk, submodule_mk, submodule_mk,
    Submodule.mem_sup] at hxP hxQ
  obtain ⟨u₁, hu₁, v₁, hv₁, hx₁⟩ := hxP; obtain ⟨u₂, hu₂, v₂, hv₂, hx₂⟩ := hxQ
  obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨b₂, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  have hdiff : a₁ • p - a₂ • q = b₂ • τ q - b₁ • τ p := by
    have hsum : a₁ • p + b₁ • τ p = a₂ • q + b₂ • τ q := hx₁.trans hx₂.symm
    calc a₁ • p - a₂ • q = (a₁ • p + b₁ • τ p) - b₁ • τ p - a₂ • q := by rw [add_sub_cancel_right]
      _ = (a₂ • q + b₂ • τ q - a₂ • q) - b₁ • τ p := by rw [hsum, sub_right_comm]
      _ = b₂ • τ q - b₁ • τ p := by rw [add_sub_cancel_left]
  have hzero : a₁ • p - a₂ • q = 0 := Submodule.disjoint_def.mp hdisj _
    (ℓ.submodule.sub_mem (ℓ.submodule.smul_mem a₁ hp_sub) (ℓ.submodule.smul_mem a₂ hq_sub))
    (by
      rw [hdiff, Subspace.submodule_map]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ b₂ (Submodule.mem_map_of_mem hq_sub))
        (Submodule.smul_mem _ b₁ (Submodule.mem_map_of_mem hp_sub)))
  have ha₁ : a₁ = 0 := by
    simpa using Fintype.linearIndependent_iff.mp hli_pq ![a₁, -a₂]
      (by simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using hzero) 0
  have hb₁ : b₁ = 0 := by
    have hR0 : (-b₁) • τ p + b₂ • τ q = 0 := by
      rw [← show b₂ • τ q - b₁ • τ p = 0 from hdiff.symm.trans hzero, neg_smul, add_comm]; abel
    simpa using neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_τ ![-b₁, b₂]
      (by simpa [Fin.sum_univ_two] using hR0) 0)
  rw [← hx₁, ha₁, hb₁, zero_smul, zero_smul, add_zero]

/-- The `K`-subspace of `fixedSubmodule σ τ` cut out by `transversalLine τ P`. -/
def segreSpreadSubspace (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (P : ℙ E V) :
    Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ) :=
  (((transversalLine τ P).submodule.restrictScalars
      ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓ fixedSubmodule σ τ).comap
    (fixedSubmodule σ τ).subtype

/-- Definitional unfolding of `Projectivization.segreSpreadSubspace`. -/
theorem segreSpreadSubspace_def (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (P : ℙ E V) :
    segreSpreadSubspace σ τ P =
      (((transversalLine τ P).submodule.restrictScalars
          ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓ fixedSubmodule σ τ).comap
        (fixedSubmodule σ τ).subtype := rfl

/-- Membership criterion for `Projectivization.segreSpreadSubspace`. -/
@[simp, grind =]
theorem mem_segreSpreadSubspace_iff {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {P : ℙ E V} {u : fixedSubmodule σ τ} :
    u ∈ segreSpreadSubspace σ τ P ↔ (u : V) ∈ (transversalLine τ P).submodule := by
  simp only [segreSpreadSubspace_def, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_inf, Submodule.restrictScalars_mem, and_iff_left u.2]

/-- Every spread subspace `segreSpreadSubspace σ τ P` for `P ∈ ℓ` has `K`-dimension `2`. -/
theorem finrank_segreSpreadSubspace {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {P : ℙ E V} (hP : P ∈ ℓ) :
    Module.finrank ((σ : E →+* E).eqLocusField (RingHom.id E)) (segreSpreadSubspace σ τ P) = 2 := by
  have hdim := (Submodule.equivMapOfInjective (fixedSubmodule σ τ).subtype
    (fixedSubmodule σ τ).injective_subtype (segreSpreadSubspace σ τ P)).finrank_eq
  have hmap : (segreSpreadSubspace σ τ P).map (fixedSubmodule σ τ).subtype =
      ((transversalLine τ P).submodule.restrictScalars
        ((σ : E →+* E).eqLocusField (RingHom.id E))) ⊓ fixedSubmodule σ τ := by
    rw [segreSpreadSubspace_def, Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr inf_le_right]
  let _ : Module.Finite E (transversalLine τ P).submodule :=
    Module.finite_of_finrank_eq_succ (finrank_transversalLine_of_mem hdisj hP)
  have hfin := (finrank_inf_fixedSubmodule_eq_iff hσ_ne hτ (transversalLine τ P)).mpr
    (map_transversalLine_eq_self hτ P)
  rw [hdim, hmap, hfin, finrank_transversalLine_of_mem hdisj hP]

/-- `segreSpreadSubspace σ τ` is injective on `ℓ`. -/
theorem segreSpreadSubspace_injOn {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule) :
    Set.InjOn (segreSpreadSubspace σ τ) (ℓ : Set (ℙ E V)) := by
  intro P hP Q hQ heq; by_contra hPQ
  have hdisj_PQ := disjoint_transversalLine_of_ne hdisj hP hQ hPQ
  have hbot : segreSpreadSubspace σ τ P = ⊥ := (Submodule.eq_bot_iff _).mpr fun u hu ↦
    Subtype.ext (Submodule.disjoint_def.mp hdisj_PQ (u : V)
      (mem_segreSpreadSubspace_iff.mp hu) (mem_segreSpreadSubspace_iff.mp (heq ▸ hu)))
  have h2 := finrank_segreSpreadSubspace hσ_ne hτ hdisj hP
  rw [hbot, finrank_bot] at h2; omega

/-- The Segre–Lunardon spread `segreSpread σ τ ℓ` on `fixedSubmodule σ τ` induced by `ℓ`. -/
def segreSpread (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (ℓ : Subspace E V) :
    Set (Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)) :=
  {W | ∃ P ∈ ℓ, W = segreSpreadSubspace σ τ P}

/-- Definitional unfolding of `Projectivization.segreSpread`. -/
theorem segreSpread_def (σ : E ≃+* E) {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    (τ : V ≃ₛₗ[σ.toRingHom] V) (ℓ : Subspace E V) :
    segreSpread σ τ ℓ = {W | ∃ P ∈ ℓ, W = segreSpreadSubspace σ τ P} := rfl

/-- Membership criterion for `Projectivization.segreSpread`. -/
@[simp, grind =]
theorem mem_segreSpread_iff {σ : E ≃+* E} {σ' : E →+* E}
    [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} {ℓ : Subspace E V}
    {W : Submodule ((σ : E →+* E).eqLocusField (RingHom.id E)) (fixedSubmodule σ τ)} :
    W ∈ segreSpread σ τ ℓ ↔ ∃ P ∈ ℓ, W = segreSpreadSubspace σ τ P := Iff.rfl

private lemma map_subspace_eq_subspaceOrderIso {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (S : Subspace E V) :
    Subspace.map τ.toLinearMap τ.injective S =
      (IsCollineation.semilinearMapEquiv τ).subspaceOrderIso S := by
  apply SetLike.ext; intro p
  rw [Subspace.mem_map_iff, (IsCollineation.semilinearMapEquiv τ).mem_subspaceOrderIso_iff,
    semilinearMapEquiv_symm]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by
      have hq' := congrArg (semilinearMapEquiv τ).symm hqp
      rw [← semilinearMapEquiv_apply τ q, Equiv.symm_apply_apply, semilinearMapEquiv_symm] at hq'
      exact hq' ▸ hq,
    fun hq ↦ ⟨semilinearMapEquiv τ.symm p, hq, (semilinearMapEquiv τ).apply_symm_apply p⟩⟩

private lemma finrank_map_semilinear {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (τ : V ≃ₛₗ[σ] V) (S : Subspace E V) [Module.Finite E S.submodule] :
    Module.finrank E (Subspace.map τ.toLinearMap τ.injective S).submodule =
      Module.finrank E S.submodule := by
  rw [map_subspace_eq_subspaceOrderIso]
  exact (IsCollineation.semilinearMapEquiv τ).finrank_subspaceOrderIso S

private lemma isCompl_map_of_disjoint [FiniteDimensional E V]
    {σ : E →+* E} {σ' : E →+* E} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : V ≃ₛₗ[σ] V} (hV : Module.finrank E V = 4) {ℓ : Subspace E V}
    (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule) :
    IsCompl ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule := by
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq ℓ.submodule
    (Subspace.map τ.toLinearMap τ.injective ℓ).submodule
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hℓ, finrank_map_semilinear τ ℓ] at hgrass
  omega

/-- **Segre–Lunardon spread theorem**: in `dim_E V = 4`, if `ℓ` is a projective line disjoint from
`ℓ^τ`, then `segreSpread σ τ ℓ` is a `2`-spread (`1`-spread in `ℙ K (fixedSubmodule σ τ)`). -/
theorem isSpread_segreSpread [FiniteDimensional E V] (hV : Module.finrank E V = 4)
    {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule) :
    IsSpread 2 (segreSpread σ τ ℓ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩; exact finrank_segreSpreadSubspace hσ_ne hτ hdisj hP
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    have hdisj_PQ := disjoint_transversalLine_of_ne hdisj hP hQ (fun h ↦ hne (h ▸ rfl))
    rw [Submodule.disjoint_def]; intro u huP huQ
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj_PQ (u : V)
      (mem_segreSpreadSubspace_iff.mp huP) (mem_segreSpreadSubspace_iff.mp huQ))
  · intro u hu0
    let ℓ' := Subspace.map τ.toLinearMap τ.injective ℓ
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, _⟩ :=
      Submodule.existsUnique_add_of_isCompl (isCompl_map_of_disjoint hV hℓ hdisj) (u : V)
    have hxy_val : x + y = (u : V) := hxy
    have hxy_τ : x + y = τ y + τ x := by
      calc x + y = (u : V) := hxy_val
        _ = τ (u : V) := (mem_fixedSubmodule_iff.mp u.2).symm
        _ = τ x + τ y := by rw [← hxy_val, map_add]
        _ = τ y + τ x := add_comm _ _
    have hτx : τ x ∈ ℓ'.submodule := by
      rw [Subspace.submodule_map]; exact Submodule.mem_map_of_mem hx
    have hτy : τ y ∈ ℓ.submodule := by
      rw [Subspace.submodule_map] at hy
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy
      have hzy' : τ z = y := hzy; rw [← hzy', hτ z]; exact hz
    have hdiff : x - τ y = τ x - y := by
      calc x - τ y = (x + y) - y - τ y := by rw [add_sub_cancel_right]
        _ = (τ y + τ x - τ y) - y := by rw [hxy_τ, sub_right_comm]
        _ = τ x - y := by rw [add_sub_cancel_left]
    have hdiff0 : x - τ y = 0 := Submodule.disjoint_def.mp hdisj _
      (ℓ.submodule.sub_mem hx hτy) (hdiff ▸ ℓ'.submodule.sub_mem hτx hy)
    have hy_eq : y = τ x := eq_comm.mp (sub_eq_zero.mp (hdiff.symm.trans hdiff0))
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have hxy0 : x + y = 0 := by rw [hy_eq, h0, map_zero, add_zero]
      exact hu0 (Subtype.ext (hxy_val.symm.trans hxy0))
    let P := mk E x hx0
    refine ⟨segreSpreadSubspace σ τ P, ⟨P, (Subspace.mem_submodule_iff ℓ hx0).mp hx, rfl⟩,
      mem_segreSpreadSubspace_iff.mpr ?_⟩
    rw [← hxy_val, hy_eq, submodule_transversalLine, semilinearMapEquiv_mk, submodule_mk,
      submodule_mk]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (τ x)))

/-- Over a finite field `E`, the Segre–Lunardon spread `segreSpread σ τ ℓ` has exact cardinality
`Nat.card K ^ 2 + 1`. -/
theorem ncard_segreSpread [Finite E]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule) :
    (segreSpread σ τ ℓ).ncard =
      Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)) ^ 2 + 1 := by
  let K := (σ : E →+* E).eqLocusField (RingHom.id E)
  have himg : segreSpread σ τ ℓ = segreSpreadSubspace σ τ '' (ℓ : Set (ℙ E V)) := by
    ext W; simp only [Set.mem_ofPred_eq, segreSpread_def, Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨P, hP, hW⟩ ↦ ⟨P, hP, hW.symm⟩, fun ⟨P, hP, hW⟩ ↦ ⟨P, hP, hW.symm⟩⟩
  rw [himg, (segreSpreadSubspace_injOn hσ_ne hτ hdisj).ncard_image]
  let e : ℙ E ℓ.submodule ≃ (ℓ : Set (ℙ E V)) :=
    { toFun := fun P ↦ ⟨Projectivization.map ℓ.submodule.subtype ℓ.submodule.injective_subtype P,
        by induction P using ind with | h v hv =>
          rw [map_mk]; exact (Subspace.mem_submodule_iff ℓ _).mp v.2⟩
      invFun := fun P ↦ mk E ⟨P.1.rep,
          (Subspace.mem_submodule_iff ℓ P.1.rep_ne_zero).mpr (by rw [P.1.mk_rep]; exact P.2)⟩
        (fun h ↦ P.1.rep_ne_zero (congrArg Subtype.val h))
      left_inv := fun P ↦ by
        induction P using ind with | h v hv =>
        have hp1 : Projectivization.map ℓ.submodule.subtype ℓ.submodule.injective_subtype
            (mk E v hv) = mk E (v : V) (Subtype.coe_injective.ne hv) := map_mk _ _ v hv
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff E _ _ _ _).mp
          ((Projectivization.map _ _ _).mk_rep.trans hp1)
        exact (mk_eq_mk_iff' E _ _ _ hv).mpr ⟨(c : E), Subtype.ext (by
          simpa [Units.smul_def] using hc)⟩
      right_inv := fun P ↦ by apply Subtype.ext; dsimp only; rw [map_mk]; exact P.1.mk_rep }
  have hcard_ℓ : (ℓ : Set (ℙ E V)).ncard = Nat.card E + 1 := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Projectivization.card_of_finrank_two E _ hℓ]
  have hEK : Module.finrank K E = 2 :=
    RingHom.finrank_eqLocusField_eq_two hσ (toRingHom_ne_id_of_ne_refl hσ_ne)
  let _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  rw [hcard_ℓ, Module.natCard_eq_pow_finrank (K := K) (V := E), hEK]

private lemma basis_fin2_coeff_eq {M : Type*} [AddCommGroup M] [Module E M]
    (b : Module.Basis (Fin 2) E M) {a₀ a₁ : E} (h : a₀ • b 0 + a₁ • b 1 = 0) :
    a₀ = 0 ∧ a₁ = 0 := by
  have hc := Fintype.linearIndependent_iff.mp b.linearIndependent ![a₀, a₁]
    (by simpa [Fin.sum_univ_two] using h)
  exact ⟨by simpa using hc 0, by simpa using hc 1⟩

private lemma eq_left_of_disjoint_map_transversal [FiniteDimensional E V]
    (hV : Module.finrank E V = 4)
    {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {M : Subspace E V} (hM : Module.finrank E M.submodule = 2)
    (hM_disj : Disjoint M.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    (hmeet : ∀ P ∈ ℓ, ((M : Set (ℙ E V)) ∩ transversalLine τ P).Nonempty) :
    M = ℓ := by
  let ℓ' := Subspace.map τ.toLinearMap τ.injective ℓ
  have hcompl := isCompl_map_of_disjoint hV hℓ hdisj
  let π₁ : M.submodule →ₗ[E] ℓ.submodule :=
    (ℓ.submodule.projectionOnto ℓ'.submodule hcompl).comp M.submodule.subtype
  have hπ₁_inj : Function.Injective π₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨v, hvM⟩ hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.projectionOnto_apply_eq_zero_iff] at hv
    exact Subtype.ext (Submodule.disjoint_def.mp hM_disj v hvM hv)
  have hπ₁_surj : Function.Surjective π₁ := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj hπ₁_inj, hM, hℓ])
  let e₁ : M.submodule ≃ₗ[E] ℓ.submodule := LinearEquiv.ofBijective π₁ ⟨hπ₁_inj, hπ₁_surj⟩
  let f : ℓ.submodule →ₗ[E] ℓ'.submodule :=
    (ℓ'.submodule.projectionOnto ℓ.submodule hcompl.symm).comp
      (M.submodule.subtype.comp e₁.symm.toLinearMap)
  have hf_decomp : ∀ x : ℓ.submodule, (e₁.symm x : V) = (x : V) + (f x : V) := fun x ↦ by
    have hsum := Submodule.projection_add_projection_eq_self hcompl (e₁.symm x : V)
    have hx_eq : ℓ.submodule.projection ℓ'.submodule hcompl (e₁.symm x : V) = (x : V) :=
      congrArg Subtype.val (e₁.apply_symm_apply x)
    rw [hx_eq] at hsum; exact hsum.symm
  have hf_collinear : ∀ x : ℓ.submodule, ∃ c : E, τ (f x : V) = c • (x : V) := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, map_zero, zero_smul]⟩
    · have hxV : (x : V) ≠ 0 := Subtype.coe_injective.ne hx0
      obtain ⟨Q, hQM, hQP⟩ := hmeet (mk E (x : V) hxV) ((Subspace.mem_submodule_iff ℓ hxV).mp x.2)
      induction Q using ind with | h w hw =>
      rw [SetLike.mem_coe] at hQM hQP
      have hwM : w ∈ M.submodule := (Subspace.mem_submodule_iff M hw).mpr hQM
      have hwP : w ∈ (E ∙ (x : V)) ⊔ (E ∙ τ (x : V)) := by
        have hm := (Subspace.mem_submodule_iff (transversalLine τ (mk E (x : V) hxV)) hw).mpr hQP
        rwa [submodule_transversalLine, semilinearMapEquiv_mk, submodule_mk, submodule_mk] at hm
      obtain ⟨u, hu, z, hz, hw_eq⟩ := Submodule.mem_sup.mp hwP
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
      let y : ℓ.submodule := e₁ ⟨w, hwM⟩
      have hy_decomp : w = (y : V) + (f y : V) := by
        simpa only [show (e₁.symm y : V) = w from by simp [y]] using hf_decomp y
      obtain ⟨_, _, _, huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl w
      have hL := huniq y (f y) hy_decomp.symm
      have hR := huniq ⟨a • (x : V), ℓ.submodule.smul_mem a x.2⟩ ⟨b • τ (x : V), by
        rw [Subspace.submodule_map]; exact Submodule.smul_mem _ b (Submodule.mem_map_of_mem x.2)⟩
        hw_eq
      have hy_a : (y : V) = a • (x : V) := congrArg Subtype.val (hL.1.trans hR.1.symm)
      have hfy_b : (f y : V) = b • τ (x : V) := congrArg Subtype.val (hL.2.trans hR.2.symm)
      have ha0 : a ≠ 0 := fun ha ↦ by
        rw [ha, zero_smul] at hy_a
        have hy0 : y = 0 := Subtype.ext hy_a
        exact hw (congrArg Subtype.val (e₁.injective (hy0.trans (map_zero e₁).symm)))
      have hy_eq : y = a • x := Subtype.ext hy_a
      have hfx_eq : (f x : V) = (a⁻¹ * b) • τ (x : V) := by
        have hfy_smul : (f y : V) = a • (f x : V) := by rw [hy_eq, map_smul]; rfl
        rw [hfy_smul] at hfy_b
        simpa [smul_smul, inv_mul_cancel₀ ha0, mul_assoc] using congrArg (a⁻¹ • ·) hfy_b
      exact ⟨σ (a⁻¹ * b), by rw [hfx_eq, τ.map_smulₛₗ, hτ (x : V)]; rfl⟩
  let b : Module.Basis (Fin 2) E ℓ.submodule :=
    (Module.finBasis E ℓ.submodule).reindex (finCongr hℓ)
  let e₀ := b 0; let e₁b := b 1
  obtain ⟨c₀, hc₀⟩ := hf_collinear e₀; obtain ⟨c₁, hc₁⟩ := hf_collinear e₁b
  obtain ⟨c₀₁, hc₀₁⟩ := hf_collinear (e₀ + e₁b)
  have hc₁_eq : c₁ = c₀ := by
    have hV_eq : c₀ • (e₀ : V) + c₁ • (e₁b : V) = c₀₁ • ((e₀ + e₁b : ℓ.submodule) : V) := by
      rw [← hc₀, ← hc₁, ← hc₀₁, ← map_add, ← Submodule.coe_add, ← map_add]
    have hcomb : (c₀ - c₀₁) • e₀ + (c₁ - c₀₁) • e₁b = 0 := Subtype.ext <| by
      simp only [Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero, smul_add] at hV_eq ⊢
      have h0 := sub_eq_zero.mpr hV_eq; simp only [sub_smul]; rw [← h0]; abel
    have hcoeff := basis_fin2_coeff_eq b hcomb
    exact (sub_eq_zero.mp hcoeff.2).trans (sub_eq_zero.mp hcoeff.1).symm
  obtain ⟨θ, hθ⟩ := exists_map_ne_self hσ_ne
  obtain ⟨ν, hν⟩ := hf_collinear (e₀ + θ • e₁b)
  have hc₀_zero : c₀ = 0 := by
    have hτ_sum : τ (f (e₀ + θ • e₁b) : V) = c₀ • (e₀ : V) + (σ θ * c₀) • (e₁b : V) := by
      rw [map_add, map_smul, Submodule.coe_add, SetLike.val_smul, map_add, τ.map_smulₛₗ, hc₀,
        hc₁, hc₁_eq, smul_smul]; rfl
    have hV_eq : c₀ • (e₀ : V) + (σ θ * c₀) • (e₁b : V) =
        ν • ((e₀ + θ • e₁b : ℓ.submodule) : V) := hτ_sum.symm.trans hν
    have hcomb : (c₀ - ν) • e₀ + (σ θ * c₀ - ν * θ) • e₁b = 0 := Subtype.ext <| by
      simp only [Submodule.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero, smul_add,
        smul_smul] at hV_eq ⊢
      have h0 := sub_eq_zero.mpr hV_eq; simp only [sub_smul]; rw [← h0]; abel
    have hcoeff := basis_fin2_coeff_eq b hcomb
    have hθ_eq : σ θ * c₀ - c₀ * θ = 0 := (sub_eq_zero.mp hcoeff.1).symm ▸ hcoeff.2
    exact (mul_eq_zero.mp (by linear_combination hθ_eq : c₀ * (σ θ - θ) = 0)).resolve_right
      (sub_ne_zero.mpr hθ)
  have hf_zero : ∀ x : ℓ.submodule, f x = 0 := fun x ↦ by
    have hfe₀ : f e₀ = 0 := Subtype.ext (τ.injective (by
      rw [ZeroMemClass.coe_zero, map_zero, hc₀, hc₀_zero, zero_smul]))
    have hfe₁ : f e₁b = 0 := Subtype.ext (τ.injective (by
      rw [ZeroMemClass.coe_zero, map_zero, hc₁, hc₁_eq, hc₀_zero, zero_smul]))
    have hs := (b.sum_repr x).symm; rw [Fin.sum_univ_two] at hs
    rw [hs, map_add, map_smul, map_smul, hfe₀, hfe₁, smul_zero, smul_zero, add_zero]
  have hM_le : M.submodule ≤ ℓ.submodule := fun w hwM ↦ by
    let x := e₁ ⟨w, hwM⟩
    have hx_eq : w = (x : V) + (f x : V) := by
      simpa only [show (e₁.symm x : V) = w from by simp [x]] using hf_decomp x
    rw [hx_eq, hf_zero x, ZeroMemClass.coe_zero, add_zero]; exact x.2
  exact Subspace.submodule.injective (Submodule.eq_of_le_of_finrank_eq hM_le (hM.trans hℓ.symm))

private lemma mem_span_map_of_meet_transversal {σ : E →+* E} {σ' : E →+* E}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : V ≃ₛₗ[σ] V} {ℓ M : Subspace E V}
    (hcompl : IsCompl ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {p₀ q₀' : V} (hp₀ : p₀ ≠ 0) (hp₀ℓ : p₀ ∈ ℓ.submodule)
    (hq₀'ℓ' : q₀' ∈ (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    (hM_span : (E ∙ p₀) ⊔ (E ∙ q₀') = M.submodule)
    {x : V} (hx : x ≠ 0) (hxℓ : x ∈ ℓ.submodule)
    (hx_not : ∀ a c : E, a • p₀ = c • x → c = 0)
    (hmeet : ((M : Set (ℙ E V)) ∩ transversalLine τ (mk E x hx)).Nonempty) :
    q₀' ∈ (E ∙ τ x) := by
  let ℓ' := Subspace.map τ.toLinearMap τ.injective ℓ
  obtain ⟨Q, hQM, hQP⟩ := hmeet
  induction Q using ind with | h w hw =>
  rw [SetLike.mem_coe] at hQM hQP
  have hwM : w ∈ (E ∙ p₀) ⊔ (E ∙ q₀') := hM_span ▸ (Subspace.mem_submodule_iff M hw).mpr hQM
  have hwP : w ∈ (E ∙ x) ⊔ (E ∙ τ x) := by
    have hm := (Subspace.mem_submodule_iff (transversalLine τ (mk E x hx)) hw).mpr hQP
    rwa [submodule_transversalLine, semilinearMapEquiv_mk, submodule_mk, submodule_mk] at hm
  obtain ⟨u₁, hu₁, v₁, hv₁, hw_eq⟩ := Submodule.mem_sup.mp hwM
  obtain ⟨u₂, hu₂, v₂, hv₂, hw_eq2⟩ := Submodule.mem_sup.mp hwP
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  obtain ⟨_, _, _, huniq⟩ := Submodule.existsUnique_add_of_isCompl hcompl w
  have hL := huniq ⟨a • p₀, ℓ.submodule.smul_mem a hp₀ℓ⟩
    ⟨b • q₀', ℓ'.submodule.smul_mem b hq₀'ℓ'⟩ hw_eq
  have hR := huniq ⟨c • x, ℓ.submodule.smul_mem c hxℓ⟩
    ⟨d • τ x, by
      rw [Subspace.submodule_map]; exact Submodule.smul_mem _ d (Submodule.mem_map_of_mem hxℓ)⟩
    hw_eq2
  have hac : a • p₀ = c • x := congrArg Subtype.val (hL.1.trans hR.1.symm)
  have hbd : b • q₀' = d • τ x := congrArg Subtype.val (hL.2.trans hR.2.symm)
  have ha0 : a = 0 := by
    rw [hx_not a c hac, zero_smul, smul_eq_zero] at hac; exact hac.resolve_right hp₀
  have hb0 : b ≠ 0 := fun hb ↦ by
    rw [ha0, hb, zero_smul, zero_smul, add_zero] at hw_eq; exact hw hw_eq.symm
  have hq_eq : q₀' = (b⁻¹ * d) • τ x := by
    simpa [smul_smul, inv_mul_cancel₀ hb0, mul_assoc] using congrArg (b⁻¹ • ·) hbd
  rw [hq_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **Characterization of transversal lines of `segreSpread`**: in `dim_E V = 4`, the only
projective lines `M` meeting `transversalLine τ P` for every `P ∈ ℓ` are `ℓ` and `ℓ^τ`. -/
theorem transversal_lines_of_segreSpread_eq [FiniteDimensional E V]
    (hV : Module.finrank E V = 4)
    {σ : E ≃+* E} (hσ_ne : σ ≠ RingEquiv.refl E)
    {σ' : E →+* E} [RingHomInvPair σ.toRingHom σ'] [RingHomInvPair σ' σ.toRingHom]
    {τ : V ≃ₛₗ[σ.toRingHom] V} (hτ : Function.Involutive τ) {ℓ : Subspace E V}
    (hℓ : Module.finrank E ℓ.submodule = 2)
    (hdisj : Disjoint ℓ.submodule (Subspace.map τ.toLinearMap τ.injective ℓ).submodule)
    {M : Subspace E V} (hM : Module.finrank E M.submodule = 2)
    (hmeet : ∀ P ∈ ℓ, ((M : Set (ℙ E V)) ∩ transversalLine τ P).Nonempty) :
    M = ℓ ∨ M = Subspace.map τ.toLinearMap τ.injective ℓ := by
  let ℓ' := Subspace.map τ.toLinearMap τ.injective ℓ
  by_cases hM_disj' : Disjoint M.submodule ℓ'.submodule
  · exact Or.inl (eq_left_of_disjoint_map_transversal hV hσ_ne hτ hℓ hdisj hM hM_disj' hmeet)
  · by_cases hM_disj : Disjoint M.submodule ℓ.submodule
    · right
      let M' := Subspace.map τ.toLinearMap τ.injective M
      have hM'_disj : Disjoint M'.submodule ℓ'.submodule := by
        rw [Submodule.disjoint_def]; rintro x hxM' hxℓ'
        rw [Subspace.submodule_map] at hxM' hxℓ'
        obtain ⟨u, huM, rfl⟩ := Submodule.mem_map.mp hxM'
        obtain ⟨v, hvℓ, hv⟩ := Submodule.mem_map.mp hxℓ'
        have huv : u = v := τ.injective hv.symm; subst huv
        rw [Submodule.disjoint_def.mp hM_disj u huM hvℓ, map_zero]
      have hM'_meet : ∀ P ∈ ℓ, ((M' : Set (ℙ E V)) ∩ transversalLine τ P).Nonempty := by
        intro P hP; obtain ⟨Q, hQM, hQP⟩ := hmeet P hP
        refine ⟨semilinearMapEquiv τ Q, (Subspace.mem_map_iff _ _ _).mpr ⟨Q, hQM, rfl⟩, ?_⟩
        rw [SetLike.mem_coe, ← map_transversalLine_eq_self hτ P, Subspace.mem_map_iff]
        exact ⟨Q, hQP, rfl⟩
      have hM'_eq := eq_left_of_disjoint_map_transversal hV hσ_ne hτ hℓ hdisj
        (by rw [finrank_map_semilinear τ M, hM]) hM'_disj hM'_meet
      apply Subspace.submodule.injective
      have hsub := congrArg (fun S : Subspace E V ↦ S.submodule.map τ.toLinearMap) hM'_eq
      dsimp only [M'] at hsub; rw [Subspace.submodule_map] at hsub ⊢
      have hMM : (M.submodule.map τ.toLinearMap).map τ.toLinearMap = M.submodule := by
        ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨_, ⟨u, hu, huw⟩, hwv⟩ ↦ (hwv ▸ huw ▸ hτ u) ▸ hu,
          fun hv ↦ ⟨τ v, ⟨v, hv, rfl⟩, hτ v⟩⟩
      rwa [hMM] at hsub
    · exfalso
      obtain ⟨p₀, hp₀_inf, hp₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ hM_disj (disjoint_iff.mpr hbot))
      obtain ⟨q₀', hq₀'_inf, hq₀'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ hM_disj' (disjoint_iff.mpr hbot))
      have hM_span : (E ∙ p₀) ⊔ (E ∙ q₀') = M.submodule := by
        refine Submodule.eq_of_le_of_finrank_eq
          (sup_le ((Submodule.span_singleton_le_iff_mem p₀ _).mpr hp₀_inf.1)
            ((Submodule.span_singleton_le_iff_mem q₀' _).mpr hq₀'_inf.1)) ?_
        have hdisj_pq : Disjoint (E ∙ p₀) (E ∙ q₀') :=
          hdisj.mono ((Submodule.span_singleton_le_iff_mem p₀ _).mpr hp₀_inf.2)
            ((Submodule.span_singleton_le_iff_mem q₀' _).mpr hq₀'_inf.2)
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (E ∙ p₀) (E ∙ q₀')
        rw [disjoint_iff.mp hdisj_pq, finrank_bot, add_zero, finrank_span_singleton hp₀,
          finrank_span_singleton hq₀'] at hgrass; omega
      have hp₁_ex : ∃ p₁ ∈ ℓ.submodule, p₁ ∉ (E ∙ p₀) := by
        by_contra hall; push Not at hall
        have hfin_le := Submodule.finrank_mono (fun x hx ↦ hall x hx : ℓ.submodule ≤ (E ∙ p₀))
        rw [hℓ, finrank_span_singleton hp₀] at hfin_le; omega
      obtain ⟨p₁, hp₁ℓ, hp₁_not⟩ := hp₁_ex
      have hp₁ : p₁ ≠ 0 := fun h0 ↦ hp₁_not (h0 ▸ Submodule.zero_mem _)
      have hp₀₁ : p₀ + p₁ ≠ 0 := fun h0 ↦ hp₁_not (by
        rw [show p₁ = (-1 : E) • p₀ from by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right h0]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p₀))
      have hcompl := isCompl_map_of_disjoint hV hℓ hdisj
      have hq₀'_1 : q₀' ∈ (E ∙ τ p₁) := mem_span_map_of_meet_transversal hcompl hp₀ hp₀_inf.2
        hq₀'_inf.2 hM_span hp₁ hp₁ℓ (fun a c hac ↦ by
          by_contra hc; apply hp₁_not
          have h := congrArg (c⁻¹ • ·) hac.symm
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul] at h
          exact h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p₀))
        (hmeet (mk E p₁ hp₁) ((Subspace.mem_submodule_iff ℓ hp₁).mp hp₁ℓ))
      have hq₀'_2 : q₀' ∈ (E ∙ τ (p₀ + p₁)) := mem_span_map_of_meet_transversal hcompl hp₀ hp₀_inf.2
        hq₀'_inf.2 hM_span hp₀₁ (ℓ.submodule.add_mem hp₀_inf.2 hp₁ℓ) (fun a c hac ↦ by
          by_contra hc; apply hp₁_not
          have hdiff : c • p₁ = (a - c) • p₀ := by rw [sub_smul, hac, smul_add, add_sub_cancel_left]
          have h := congrArg (c⁻¹ • ·) hdiff
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul] at h
          exact h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p₀))
        (hmeet (mk E (p₀ + p₁) hp₀₁)
          ((Subspace.mem_submodule_iff ℓ hp₀₁).mp (ℓ.submodule.add_mem hp₀_inf.2 hp₁ℓ)))
      rw [map_add] at hq₀'_2
      obtain ⟨k₁, hk₁⟩ := Submodule.mem_span_singleton.mp hq₀'_1
      obtain ⟨k₂, hk₂⟩ := Submodule.mem_span_singleton.mp hq₀'_2
      have hk₂0 : k₂ ≠ 0 := by rintro rfl; rw [zero_smul] at hk₂; exact hq₀' hk₂.symm
      have hτp₀_mem : τ p₀ ∈ (E ∙ τ p₁) := by
        have h1 : k₂ • τ p₀ = (k₁ - k₂) • τ p₁ := by
          rw [sub_smul, ← hk₂.trans hk₁.symm, smul_add, add_sub_cancel_right]
        have h2 := congrArg (k₂⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hk₂0, one_smul, smul_smul] at h2
        exact h2 ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hτp₀_mem
      have hp₀_t : p₀ = σ' t • p₁ := by
        have h0 := congrArg τ.symm ht.symm
        rwa [τ.symm_apply_apply, τ.symm.map_smulₛₗ, τ.symm_apply_apply] at h0
      have ht0 : σ' t ≠ 0 := fun h0 ↦ hp₀ (by rw [h0, zero_smul] at hp₀_t; exact hp₀_t)
      have h := congrArg ((σ' t)⁻¹ • ·) hp₀_t.symm
      rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h
      exact hp₁_not (h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p₀))

end SegreSpread

/-! ### 4. Concrete Witnesses on `GaloisField 2 2` -/

section Witnesses

namespace BaerInvolution
scoped instance (priority := low) instBaerInvRingHomInvPair
    {R₁ R₂ : Type*} [Field R₁] [Field R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

scoped instance (priority := low) instBaerInvRingHomInvPairSymm
    {R₁ R₂ : Type*} [Field R₁] [Field R₂] (e : R₁ ≃+* R₂) :
    RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
end BaerInvolution
open scoped BaerInvolution

/-- The Frobenius involution `x ↦ x ^ 2` on `GaloisField 2 2` as a `RingEquiv`. -/
noncomputable def baerFrobGF4 : GaloisField 2 2 ≃+* GaloisField 2 2 where
  toFun := iterateFrobenius (GaloisField 2 2) 2 1
  invFun := iterateFrobenius (GaloisField 2 2) 2 1
  left_inv := FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.involutive
  right_inv := FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.involutive
  map_mul' := (iterateFrobenius (GaloisField 2 2) 2 1).map_mul
  map_add' := (iterateFrobenius (GaloisField 2 2) 2 1).map_add

/-- Evaluative formula for `baerFrobGF4`. -/
@[simp]
theorem baerFrobGF4_apply (x : GaloisField 2 2) : baerFrobGF4 x = x ^ 2 := by
  change iterateFrobenius (GaloisField 2 2) 2 1 x = x ^ 2; rw [iterateFrobenius_def, pow_one]

/-- `baerFrobGF4` is an involution. -/
theorem baerFrobGF4_involutive : Function.Involutive baerFrobGF4 :=
  FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.involutive

/-- `baerFrobGF4` is not the identity automorphism. -/
theorem baerFrobGF4_ne_refl : baerFrobGF4 ≠ RingEquiv.refl (GaloisField 2 2) := fun h ↦
  FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.ne_id
    (RingHom.ext fun x ↦ DFunLike.congr_fun h x)

/-- The involutive `baerFrobGF4`-semilinear coordinate-block swap
`(x₀, x₁, x₂, x₃) ↦ (x₂^2, x₃^2, x₀^2, x₁^2)` on `Fin 4 → GaloisField 2 2`. -/
noncomputable def baerSwapInvGF4 :
    (Fin 4 → GaloisField 2 2) ≃ₛₗ[baerFrobGF4.toRingHom] (Fin 4 → GaloisField 2 2) where
  toFun v i := baerFrobGF4 (v (![2, 3, 0, 1] i))
  invFun v i := baerFrobGF4 (v (![2, 3, 0, 1] i))
  left_inv v := by ext i; fin_cases i <;> exact baerFrobGF4_involutive _
  right_inv v := by ext i; fin_cases i <;> exact baerFrobGF4_involutive _
  map_add' u v := by ext i; simp [map_add]
  map_smul' c v := by ext i; simp [RingEquiv.toRingHom_eq_coe, map_mul]

/-- Coordinatewise evaluation of `baerSwapInvGF4`. -/
@[simp]
theorem baerSwapInvGF4_apply (v : Fin 4 → GaloisField 2 2) (i : Fin 4) :
    baerSwapInvGF4 v i = v (![2, 3, 0, 1] i) ^ 2 := by
  change baerFrobGF4 (v (![2, 3, 0, 1] i)) = _; rw [baerFrobGF4_apply]

/-- `baerSwapInvGF4` is involutive. -/
theorem baerSwapInvGF4_involutive : Function.Involutive baerSwapInvGF4 := baerSwapInvGF4.left_inv

/-- The skew coordinate line `span(e₀, e₁)` in `ℙ (GaloisField 2 2) (Fin 4 → GaloisField 2 2)`. -/
noncomputable def baerSkewLineGF4 : Subspace (GaloisField 2 2) (Fin 4 → GaloisField 2 2) :=
  (Submodule.span (GaloisField 2 2)
    {Pi.single (0 : Fin 4) (1 : GaloisField 2 2), Pi.single (1 : Fin 4) 1}).projectivization

/-- Underlying submodule of `baerSkewLineGF4`. -/
@[simp]
theorem submodule_baerSkewLineGF4 :
    baerSkewLineGF4.submodule =
      Submodule.span (GaloisField 2 2)
        {Pi.single (0 : Fin 4) (1 : GaloisField 2 2), Pi.single (1 : Fin 4) 1} :=
  Subspace.submodule.apply_symm_apply _

private lemma mem_baerSkewLineGF4_iff {v : Fin 4 → GaloisField 2 2} :
    v ∈ baerSkewLineGF4.submodule ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [submodule_baerSkewLineGF4, ← Set.singleton_union, Submodule.span_union, Submodule.mem_sup]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂; simp
  · intro ⟨hv2, hv3⟩
    refine ⟨v 0 • Pi.single 0 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      v 1 • Pi.single 1 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i; fin_cases i <;> simp [hv2, hv3]

/-- `baerSkewLineGF4` has vector dimension `2`. -/
theorem finrank_baerSkewLineGF4 :
    Module.finrank (GaloisField 2 2) baerSkewLineGF4.submodule = 2 := by
  let v : Fin 2 → (Fin 4 → GaloisField 2 2) := ![Pi.single 0 1, Pi.single 1 1]
  have hli : LinearIndependent (GaloisField 2 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i <;> [simpa [v] using congrFun hc 0; simpa [v] using congrFun hc 1]
  have hsp : baerSkewLineGF4.submodule = Submodule.span (GaloisField 2 2) (Set.range v) := by
    rw [submodule_baerSkewLineGF4]; congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, v]
    tauto
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- `baerSkewLineGF4` is disjoint from its image under `baerSwapInvGF4`. -/
theorem disjoint_baerSkewLineGF4 :
    Disjoint baerSkewLineGF4.submodule
      (Subspace.map baerSwapInvGF4.toLinearMap baerSwapInvGF4.injective
        baerSkewLineGF4).submodule := by
  rw [Submodule.disjoint_def]; intro v hv1 hv2
  rw [mem_baerSkewLineGF4_iff] at hv1; rw [Subspace.submodule_map, Submodule.mem_map] at hv2
  obtain ⟨u, hu, rfl⟩ := hv2; rw [mem_baerSkewLineGF4_iff] at hu
  ext i; fin_cases i
  · change baerSwapInvGF4 u 0 = 0
    rw [baerSwapInvGF4_apply, show (![2, 3, 0, 1] : Fin 4 → Fin 4) 0 = 2 from rfl, hu.1]; simp
  · change baerSwapInvGF4 u 1 = 0
    rw [baerSwapInvGF4_apply, show (![2, 3, 0, 1] : Fin 4 → Fin 4) 1 = 3 from rfl, hu.2]; simp
  · exact hv1.1
  · exact hv1.2

/-- Positive witness: `fixedSubmodule baerFrobGF4 baerSwapInvGF4` defines a subgeometry of
`ℙ (GaloisField 2 2) (Fin 4 → GaloisField 2 2)`. -/
theorem isSubgeometry_baerGF4 :
    IsSubgeometry (GaloisField 2 2) (fixedSubmodule baerFrobGF4 baerSwapInvGF4) :=
  isSubgeometry_fixedSubmodule baerFrobGF4_involutive baerFrobGF4_ne_refl baerSwapInvGF4_involutive

/-- Positive witness: `segreSpread baerFrobGF4 baerSwapInvGF4 baerSkewLineGF4` is a `2`-spread. -/
theorem isSpread_segreSpread_baerGF4 :
    IsSpread 2 (segreSpread baerFrobGF4 baerSwapInvGF4 baerSkewLineGF4) :=
  isSpread_segreSpread (by rw [Module.finrank_fin_fun]) baerFrobGF4_ne_refl
    baerSwapInvGF4_involutive finrank_baerSkewLineGF4 disjoint_baerSkewLineGF4

/-- Positive witness: `segreSpread baerFrobGF4 baerSwapInvGF4 baerSkewLineGF4` has cardinality
`5`. -/
theorem ncard_segreSpread_baerGF4 :
    (segreSpread baerFrobGF4 baerSwapInvGF4 baerSkewLineGF4).ncard = 5 := by
  rw [ncard_segreSpread baerFrobGF4_involutive baerFrobGF4_ne_refl baerSwapInvGF4_involutive
    finrank_baerSkewLineGF4 disjoint_baerSkewLineGF4]
  let K := (baerFrobGF4 : GaloisField 2 2 →+* GaloisField 2 2).eqLocusField
    (RingHom.id (GaloisField 2 2))
  have hEK : Module.finrank K (GaloisField 2 2) = 2 :=
    RingHom.finrank_eqLocusField_eq_two baerFrobGF4_involutive
      (toRingHom_ne_id_of_ne_refl baerFrobGF4_ne_refl)
  have hcardE : Nat.card (GaloisField 2 2) = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := GaloisField 2 2), hEK]
  rw [← hcardE, show Nat.card (GaloisField 2 2) = 4 by simpa using GaloisField.card 2 2 two_ne_zero]

/-- Negative witness: `baerSkewLineGF4` is not fixed by `baerSwapInvGF4`. -/
theorem map_baerSkewLineGF4_ne_self :
    Subspace.map baerSwapInvGF4.toLinearMap baerSwapInvGF4.injective baerSkewLineGF4 ≠
      baerSkewLineGF4 := by
  intro heq; have hdisj := disjoint_baerSkewLineGF4; rw [heq, disjoint_self] at hdisj
  have h2 := finrank_baerSkewLineGF4; rw [hdisj, finrank_bot] at h2; omega

/-- Negative witness: `baerSkewLineGF4` meets `fixedSubmodule baerFrobGF4 baerSwapInvGF4`
trivially (in dimension `0 ≠ 2`). -/
theorem finrank_inf_baerSkewLineGF4_eq_zero :
    Module.finrank ((baerFrobGF4 : _ →+* _).eqLocusField (RingHom.id (GaloisField 2 2)))
      ↥((baerSkewLineGF4.submodule.restrictScalars
          ((baerFrobGF4 : _ →+* _).eqLocusField (RingHom.id (GaloisField 2 2)))) ⊓
        fixedSubmodule baerFrobGF4 baerSwapInvGF4) = 0 := by
  have hbot : (baerSkewLineGF4.submodule.restrictScalars
        ((baerFrobGF4 : _ →+* _).eqLocusField (RingHom.id (GaloisField 2 2)))) ⊓
      fixedSubmodule baerFrobGF4 baerSwapInvGF4 = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro v ⟨hvℓ, hvfix⟩
    have hv_map : v ∈ (Subspace.map baerSwapInvGF4.toLinearMap baerSwapInvGF4.injective
        baerSkewLineGF4).submodule := by
      rw [Subspace.submodule_map, Submodule.mem_map]
      exact ⟨v, hvℓ, mem_fixedSubmodule_iff.mp hvfix⟩
    exact Submodule.disjoint_def.mp disjoint_baerSkewLineGF4 v hvℓ hv_map
  rw [hbot, finrank_bot]

end Witnesses

end Projectivization
