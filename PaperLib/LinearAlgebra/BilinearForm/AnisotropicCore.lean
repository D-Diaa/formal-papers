module

public import PaperLib.LinearAlgebra.BilinearForm.Metabolic

import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Milnor–Husemoller Anisotropic Core Decomposition, Cancellation, and Uniqueness

Over an arbitrary field `K` (including characteristic `2`, where orthogonal Witt cancellation fails
for general symmetric bilinear spaces), Milnor and Husemoller proved that every finite-dimensional
nondegenerate symmetric bilinear space `(V, B)` splits orthogonally into a nondegenerate symmetric
anisotropic core `(A, B|_A)` and a metabolic complement `(M, B|_M)`, that metabolic summands cancel
inside metabolic spaces, and that the anisotropic core is unique up to isometric equivalence.

## Main declarations

- `LinearMap.BilinForm.exists_metabolic_plane_of_isotropic_ne_zero`: any nonzero isotropic vector
  `x` (`B x x = 0`) splits off a `2`-dimensional nondegenerate metabolic plane `P = K x ⊕ K y` with
  `1`-dimensional Lagrangian `K ∙ x` and `IsCompl P (B.orthogonal P)`.
- `LinearMap.BilinForm.exists_anisotropic_metabolic_decomposition`: existence of an orthogonal
  decomposition `V = A ⊕ B.orthogonal A` into an anisotropic core `A` and a metabolic summand
  `B.orthogonal A`.
- `LinearMap.BilinForm.IsSymm.anisotropicCoreSubmodule`,
  `LinearMap.BilinForm.IsSymm.anisotropicCoreForm`,
  `LinearMap.BilinForm.IsSymm.metabolicPartSubmodule`,
  `LinearMap.BilinForm.IsSymm.metabolicPartForm`,
  `LinearMap.BilinForm.IsSymm.anisotropicCoreDecomposition`: canonical extracted anisotropic core
  submodule, restricted form, metabolic complement, and isometric equivalence
  `B.IsometryEquiv ((hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd))`.
- `LinearMap.BilinForm.isMetabolic_prod_iff_of_isMetabolic_right`,
  `LinearMap.BilinForm.isMetabolic_prod_iff_of_isMetabolic_left`: metabolic cancellation of
  metabolic orthogonal summands.
- `LinearMap.BilinForm.isMetabolic_prod_neg_iff_equivalent_of_isAnisotropic`,
  `LinearMap.BilinForm.exists_metabolic_prod_equivalent_iff_equivalent_of_isAnisotropic`,
  `LinearMap.BilinForm.exists_metabolic_prod_equivalent_iff_isMetabolic_prod_neg_of_isAnisotropic`:
  Milnor–Husemoller uniqueness of the anisotropic core up to isometric equivalence.
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm

universe u v

variable {K : Type u} [Field K]

section IsotropicPlane

variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Isotropic vector splits a metabolic plane**: if `x ≠ 0` satisfies `B x x = 0` in a
finite-dimensional nondegenerate symmetric space `(V, B)`, there exists `y : V` with `B x y = 1`
such that `P = Submodule.span K {x, y}` is `2`-dimensional, nondegenerate, metabolic (with
`1`-dimensional Lagrangian `K ∙ x`), and `IsCompl P (B.orthogonal P)`. -/
theorem exists_metabolic_plane_of_isotropic_ne_zero {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) {x : V} (hx0 : x ≠ 0) (hxx : B x x = 0) :
    ∃ y : V, B x y = 1 ∧
      let P := Submodule.span K ({x, y} : Set V)
      Module.finrank K P = 2 ∧
        (B.restrict P).IsMetabolic ∧
        IsLagrangian (B.restrict P) ((K ∙ x).comap P.subtype) ∧
        IsCompl P (B.orthogonal P) := by
  obtain ⟨z, hxz⟩ : ∃ z : V, B x z ≠ 0 := by by_contra! hcon; exact hx0 (hnd.1 x hcon)
  let y : V := (B x z)⁻¹ • z
  have hxy : B x y = 1 := by simp [y, inv_mul_cancel₀ hxz]
  have hyx : B y x = 1 := by rw [hSymm.eq y x, hxy]
  let P : Submodule K V := Submodule.span K ({x, y} : Set V)
  have hxP : x ∈ P := Submodule.subset_span (by simp)
  have hyP : y ∈ P := Submodule.subset_span (by simp)
  have hli : LinearIndependent K ![x, y] := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
    have h1 := congrArg (B x) hab
    simp only [map_add, map_smul, hxx, hxy, smul_eq_mul, mul_zero, mul_one, zero_add,
      map_zero] at h1
    subst h1; simp only [zero_smul, add_zero] at hab
    have h2 := congrArg (fun v ↦ B v y) hab
    simp only [map_smul, LinearMap.smul_apply, hxy, smul_eq_mul, mul_one, LinearMap.zero_apply,
      map_zero] at h2
    exact ⟨h2, rfl⟩
  have hrange : Set.range ![x, y] = ({x, y} : Set V) := by ext; simp [or_comm]
  have hdimP : Module.finrank K P = 2 := by
    change Module.finrank K (Submodule.span K ({x, y} : Set V)) = 2
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hdisj : Disjoint P (B.orthogonal P) := Submodule.disjoint_def.mpr fun w hwP hworth ↦ by
    have hpair : P = (K ∙ x) ⊔ (K ∙ y) := Submodule.span_insert x ({y} : Set V)
    rw [hpair] at hwP
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hwP
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hc₁ : c₁ = 0 := by simpa [hxx, hxy] using mem_orthogonal_iff.mp hworth x hxP
    have hc₀ : c₀ = 0 := by simpa [hc₁, hyx] using mem_orthogonal_iff.mp hworth y hyP
    simp [hc₀, hc₁]
  have hndP := B.nondegenerate_restrict_of_disjoint_orthogonal hSymm.isRefl hdisj
  have hCompl := B.isCompl_orthogonal_of_restrict_nondegenerate hSymm.isRefl hndP
  let Lx : Submodule K P := (K ∙ x).comap P.subtype
  have hLx_eq : Lx = K ∙ (⟨x, hxP⟩ : P) := by
    ext ⟨u, hu⟩
    simp only [Lx, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩⟩
  have hxP_ne : (⟨x, hxP⟩ : P) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hdimLx : Module.finrank K Lx = 1 := by rw [hLx_eq, finrank_span_singleton hxP_ne]
  have hisoLx : IsIsotropic (B.restrict P) Lx := by
    rw [hLx_eq, isIsotropic_span_iff]
    rintro _ rfl _ rfl; simpa [restrict_apply] using hxx
  have hlagLx := hisoLx.isLagrangian_of_two_mul_finrank_eq hndP (by omega)
  exact ⟨y, hxy, hdimP, ⟨hSymm.restrict P, hndP, ⟨Lx, hlagLx⟩⟩, hlagLx, hCompl⟩

end IsotropicPlane

section Decomposition

private lemma exists_aniso_metabolic_aux (n : ℕ) :
    ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n →
      ∀ (B : BilinForm K W), B.IsSymm → B.Nondegenerate →
        ∃ A M : Submodule K W, IsCompl A M ∧
          (∀ a ∈ A, ∀ m ∈ M, B a m = 0) ∧
          (B.restrict A).IsAnisotropic ∧ (B.restrict M).IsMetabolic := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ _ hdim B hSymm hnd
    by_cases hAniso : B.IsAnisotropic
    · refine ⟨⊤, ⊥, isCompl_top_bot, fun _ _ m hm ↦ ?_,
        fun x hx ↦ Subtype.ext (hAniso x.1 hx), isMetabolic_of_subsingleton _⟩
      have hm0 : m = 0 := by simpa using hm
      rw [hm0, map_zero]
    · simp only [isAnisotropic_iff, not_forall, exists_prop] at hAniso
      obtain ⟨x, hxx, hx0⟩ := hAniso
      obtain ⟨y, _, hdimP, hMetP, _, hComplP⟩ :=
        exists_metabolic_plane_of_isotropic_ne_zero hSymm hnd hx0 hxx
      let P := Submodule.span K ({x, y} : Set W)
      let Q := B.orthogonal P
      have hdimP' : Module.finrank K P = 2 := hdimP
      have hComplPQ : IsCompl P Q := hComplP
      have hdimPQ := Submodule.finrank_add_eq_of_isCompl hComplPQ
      have hndQ := B.nondegenerate_restrict_orthogonal_of_isCompl hSymm.isRefl hnd hComplP
      obtain ⟨A', M', hCompl', horth', hAniso', hMet'⟩ :=
        ih (Module.finrank K Q) (by omega) rfl (B.restrict Q) (hSymm.restrict Q) hndQ
      let A : Submodule K W := A'.map Q.subtype
      let M₁ : Submodule K W := M'.map Q.subtype
      let M : Submodule K W := M₁ ⊔ P
      have hA_le_Q : A ≤ Q := Submodule.map_subtype_le Q A'
      have hM₁_le_Q : M₁ ≤ Q := Submodule.map_subtype_le Q M'
      have hsup_AM₁ : A ⊔ M₁ = Q := by
        rw [← Submodule.map_sup, hCompl'.sup_eq_top, Submodule.map_subtype_top]
      have hdisj_AM₁ : Disjoint A M₁ := by
        rw [Submodule.disjoint_def]
        rintro _ ⟨a', ha', rfl⟩ ⟨m', hm', heq⟩
        obtain rfl := Q.injective_subtype heq
        simp [Submodule.disjoint_def.mp hCompl'.disjoint m' ha' hm']
      have hsup_AM : A ⊔ M = ⊤ := by
        rw [← sup_assoc, hsup_AM₁, sup_comm, hComplPQ.sup_eq_top]
      have hdisj_AM : Disjoint A M := Submodule.disjoint_def.mpr fun u huA huM ↦ by
        obtain ⟨m₁, hm₁, p, hp, hm₁p⟩ := Submodule.mem_sup.mp huM
        have hpQ : p ∈ Q := eq_sub_of_add_eq' hm₁p ▸ sub_mem (hA_le_Q huA) (hM₁_le_Q hm₁)
        have hp0 : p = 0 := Submodule.disjoint_def.mp hComplPQ.disjoint p hp hpQ
        rw [hp0, add_zero] at hm₁p; subst hm₁p
        exact Submodule.disjoint_def.mp hdisj_AM₁ m₁ huA hm₁
      have horth_AM : ∀ a ∈ A, ∀ m ∈ M, B a m = 0 := fun a ha m hm ↦ by
        obtain ⟨m₁, hm₁, p, hp, rfl⟩ := Submodule.mem_sup.mp hm
        rcases Submodule.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Submodule.mem_map.mp hm₁ with ⟨m₁', hm₁', rfl⟩
        have ham₁ : B a' m₁' = 0 := horth' a' ha' m₁' hm₁'
        have hap : B a' p = 0 := hSymm.isRefl p a'.1 (a'.2 p hp)
        simp [ham₁, hap]
      have heA : ((B.restrict Q).restrict A').IsometryEquiv (B.restrict A) :=
        ⟨A'.equivMapOfInjective Q.subtype Q.injective_subtype, fun _ _ ↦ rfl⟩
      have heM₁ : ((B.restrict Q).restrict M').IsometryEquiv (B.restrict M₁) :=
        ⟨M'.equivMapOfInjective Q.subtype Q.injective_subtype, fun _ _ ↦ rfl⟩
      have hdisj_M₁P : Disjoint M₁ P := hComplPQ.symm.disjoint.mono_left hM₁_le_Q
      have hM₁_le_M : M₁ ≤ M := le_sup_left
      have hP_le_M : P ≤ M := le_sup_right
      have hCompl_sub : IsCompl (M₁.comap M.subtype) (P.comap M.subtype) :=
        ⟨Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦
            Subtype.ext (Submodule.disjoint_def.mp hdisj_M₁P z.1 hz₁ hz₂),
          codisjoint_iff.mpr <| eq_top_iff.mpr fun z _ ↦ by
            obtain ⟨m₁, hm₁, p, hp, hm₁p⟩ := Submodule.mem_sup.mp z.2
            exact Submodule.mem_sup.mpr
              ⟨⟨m₁, hM₁_le_M hm₁⟩, hm₁, ⟨p, hP_le_M hp⟩, hp, Subtype.ext hm₁p⟩⟩
      let fM₁ : M₁ ≃ₗ[K] M₁.comap M.subtype :=
        ⟨⟨⟨fun z ↦ ⟨⟨z.1, hM₁_le_M z.2⟩, z.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          fun z ↦ ⟨z.1.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let fP : P ≃ₗ[K] P.comap M.subtype :=
        ⟨⟨⟨fun z ↦ ⟨⟨z.1, hP_le_M z.2⟩, z.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          fun z ↦ ⟨z.1.1, z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let isoM : ((B.restrict M₁).prod (B.restrict P)).IsometryEquiv (B.restrict M) :=
        ⟨(fM₁.prodCongr fP).trans
            (Submodule.prodEquivOfIsCompl (M₁.comap M.subtype) (P.comap M.subtype) hCompl_sub),
          fun u v ↦ by
            simp [fM₁, fP, hSymm.isRefl v.2.1 u.1.1 ((hM₁_le_Q u.1.2) v.2.1 v.2.2),
              (hM₁_le_Q v.1.2) u.2.1 u.2.2]⟩
      exact ⟨A, M, ⟨hdisj_AM, codisjoint_iff.mpr hsup_AM⟩, horth_AM,
        heA.isAnisotropic_iff.mp hAniso',
        isoM.isMetabolic_iff.mp ((heM₁.isMetabolic_iff.mp hMet').prod hMetP)⟩

variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Existence of metabolic–anisotropic orthogonal decomposition**: every finite-dimensional
nondegenerate symmetric bilinear space `(V, B)` over a field `K` decomposes into complementary
orthogonal subspaces `A` and `M = B.orthogonal A` such that `B.restrict A` is nondegenerate
symmetric anisotropic and `B.restrict M` is metabolic. -/
theorem exists_anisotropic_metabolic_decomposition {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ A M : Submodule K V,
      M = B.orthogonal A ∧ IsCompl A M ∧ (B.restrict A).IsSymm ∧
      (B.restrict A).IsAnisotropic ∧ (B.restrict M).IsMetabolic ∧
      Nonempty (B.IsometryEquiv ((B.restrict A).prod (B.restrict M))) := by
  obtain ⟨A, M, hCompl, horth, hAniso, hMet⟩ :=
    exists_aniso_metabolic_aux (Module.finrank K V) rfl B hSymm hnd
  have hM_le : M ≤ B.orthogonal A := fun m hm a ha ↦ horth a ha m hm
  have hdimAM := Submodule.finrank_add_eq_of_isCompl hCompl
  have hdimOrth := B.finrank_orthogonal hnd A
  obtain rfl : M = B.orthogonal A := Submodule.eq_of_le_of_finrank_eq hM_le (by omega)
  exact ⟨A, B.orthogonal A, rfl, hCompl, hSymm.restrict A, hAniso, hMet,
    ⟨(IsometryEquiv.prodRestrictOrthogonal hSymm.isRefl A hCompl).symm⟩⟩

/-- Chosen anisotropic core subspace `A ≤ V` of a finite-dimensional nondegenerate symmetric
bilinear space `(V, B)` over a field `K`. -/
noncomputable def IsSymm.anisotropicCoreSubmodule {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) : Submodule K V :=
  (exists_anisotropic_metabolic_decomposition hSymm hnd).choose

/-- Explicit definition of `IsSymm.anisotropicCoreSubmodule`. -/
theorem IsSymm.anisotropicCoreSubmodule_def {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    hSymm.anisotropicCoreSubmodule hnd =
      (exists_anisotropic_metabolic_decomposition hSymm hnd).choose := rfl

/-- The metabolic orthogonal complement `B.orthogonal (hSymm.anisotropicCoreSubmodule hnd)` of the
chosen anisotropic core subspace. -/
noncomputable def IsSymm.metabolicPartSubmodule {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) : Submodule K V :=
  B.orthogonal (hSymm.anisotropicCoreSubmodule hnd)

/-- Explicit definition of `IsSymm.metabolicPartSubmodule`. -/
theorem IsSymm.metabolicPartSubmodule_def {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    hSymm.metabolicPartSubmodule hnd = B.orthogonal (hSymm.anisotropicCoreSubmodule hnd) := rfl

/-- The chosen nondegenerate symmetric anisotropic core bilinear form
`B.restrict (hSymm.anisotropicCoreSubmodule hnd)` of `(V, B)`. -/
noncomputable def IsSymm.anisotropicCoreForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    BilinForm K (hSymm.anisotropicCoreSubmodule hnd) :=
  B.restrict (hSymm.anisotropicCoreSubmodule hnd)

/-- Explicit definition of `IsSymm.anisotropicCoreForm`. -/
theorem IsSymm.anisotropicCoreForm_def {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    hSymm.anisotropicCoreForm hnd = B.restrict (hSymm.anisotropicCoreSubmodule hnd) := rfl

/-- Evaluating `hSymm.anisotropicCoreForm hnd` on elements of the anisotropic core subspace
agrees with `B`. -/
@[simp, grind =] theorem IsSymm.anisotropicCoreForm_apply {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (x y : hSymm.anisotropicCoreSubmodule hnd) :
    hSymm.anisotropicCoreForm hnd x y = B x y := rfl

/-- The metabolic complement bilinear form `B.restrict (hSymm.metabolicPartSubmodule hnd)` in the
Milnor–Husemoller decomposition of `(V, B)`. -/
noncomputable def IsSymm.metabolicPartForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    BilinForm K (hSymm.metabolicPartSubmodule hnd) :=
  B.restrict (hSymm.metabolicPartSubmodule hnd)

/-- Explicit definition of `IsSymm.metabolicPartForm`. -/
theorem IsSymm.metabolicPartForm_def {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    hSymm.metabolicPartForm hnd = B.restrict (hSymm.metabolicPartSubmodule hnd) := rfl

/-- Evaluating `hSymm.metabolicPartForm hnd` on elements of the metabolic complement agrees with
`B`. -/
@[simp, grind =] theorem IsSymm.metabolicPartForm_apply {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (x y : hSymm.metabolicPartSubmodule hnd) :
    hSymm.metabolicPartForm hnd x y = B x y := rfl

/-- `hSymm.anisotropicCoreSubmodule hnd` and `hSymm.metabolicPartSubmodule hnd` are complementary
subspaces of `V`. -/
theorem IsSymm.isCompl_anisotropicCoreSubmodule {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    IsCompl (hSymm.anisotropicCoreSubmodule hnd) (hSymm.metabolicPartSubmodule hnd) := by
  have hspec := (exists_anisotropic_metabolic_decomposition hSymm hnd).choose_spec.choose_spec
  rw [metabolicPartSubmodule_def, anisotropicCoreSubmodule_def, ← hspec.1]
  exact hspec.2.1

/-- `hSymm.anisotropicCoreForm hnd` is symmetric. -/
theorem IsSymm.isSymm_anisotropicCoreForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (hSymm.anisotropicCoreForm hnd).IsSymm := hSymm.restrict _

/-- `hSymm.anisotropicCoreForm hnd` is anisotropic. -/
theorem IsSymm.isAnisotropic_anisotropicCoreForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (hSymm.anisotropicCoreForm hnd).IsAnisotropic :=
  (exists_anisotropic_metabolic_decomposition hSymm hnd).choose_spec.choose_spec.2.2.2.1

/-- `hSymm.anisotropicCoreForm hnd` is nondegenerate. -/
theorem IsSymm.nondegenerate_anisotropicCoreForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (hSymm.anisotropicCoreForm hnd).Nondegenerate :=
  (hSymm.isAnisotropic_anisotropicCoreForm hnd).nondegenerate

/-- `hSymm.metabolicPartForm hnd` is metabolic. -/
theorem IsSymm.isMetabolic_metabolicPartForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    (hSymm.metabolicPartForm hnd).IsMetabolic := by
  have hspec := (exists_anisotropic_metabolic_decomposition hSymm hnd).choose_spec.choose_spec
  rw [metabolicPartForm_def, metabolicPartSubmodule_def, anisotropicCoreSubmodule_def, ← hspec.1]
  exact hspec.2.2.2.2.1

/-- Canonical isometric equivalence splitting `B` into its anisotropic core and metabolic
complement: `B ≅ (hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd)`. -/
noncomputable def IsSymm.anisotropicCoreDecomposition {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    B.IsometryEquiv ((hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd)) :=
  (IsometryEquiv.prodRestrictOrthogonal hSymm.isRefl
    (hSymm.anisotropicCoreSubmodule hnd) (hSymm.isCompl_anisotropicCoreSubmodule hnd)).symm

/-- Explicit definition of `IsSymm.anisotropicCoreDecomposition`. -/
theorem IsSymm.anisotropicCoreDecomposition_def {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    hSymm.anisotropicCoreDecomposition hnd =
      (IsometryEquiv.prodRestrictOrthogonal hSymm.isRefl
        (hSymm.anisotropicCoreSubmodule hnd) (hSymm.isCompl_anisotropicCoreSubmodule hnd)).symm :=
  rfl

/-- The inverse of `hSymm.anisotropicCoreDecomposition hnd` sends `(a, m)` to `(a : V) + m`. -/
@[simp, grind =] theorem IsSymm.anisotropicCoreDecomposition_symm_apply {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (p : hSymm.anisotropicCoreSubmodule hnd × hSymm.metabolicPartSubmodule hnd) :
    (hSymm.anisotropicCoreDecomposition hnd).symm p = (p.1 : V) + p.2 :=
  IsometryEquiv.prodRestrictOrthogonal_apply hSymm.isRefl
    (hSymm.anisotropicCoreSubmodule hnd) (hSymm.isCompl_anisotropicCoreSubmodule hnd) p

/-- `B` is equivalent to the orthogonal direct sum of `hSymm.anisotropicCoreForm hnd` and
`hSymm.metabolicPartForm hnd`. -/
theorem IsSymm.equivalent_anisotropicCoreForm_prod_metabolicPartForm {B : BilinForm K V}
    (hSymm : B.IsSymm) (hnd : B.Nondegenerate) :
    B.Equivalent ((hSymm.anisotropicCoreForm hnd).prod (hSymm.metabolicPartForm hnd)) :=
  ⟨hSymm.anisotropicCoreDecomposition hnd⟩

end Decomposition

section CancellationAndUniqueness

private theorem isMetabolic_of_prod_metabolic_plane
    {A P : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    {B_A : BilinForm K A} {B_P : BilinForm K P}
    (hSymmA : B_A.IsSymm) (hndA : B_A.Nondegenerate)
    (hSymmP : B_P.IsSymm) (hndP : B_P.Nondegenerate)
    {x : P} (hx0 : x ≠ 0) (hLagX : IsLagrangian B_P (K ∙ x))
    (hMet : (B_A.prod B_P).IsMetabolic) : B_A.IsMetabolic := by
  obtain ⟨L, hL⟩ := hMet.hasLagrangian
  have hdimP : Module.finrank K P = 2 := by
    have h := hLagX.two_mul_finrank hndP; rw [finrank_span_singleton hx0] at h; omega
  have hdimL : 2 * Module.finrank K L = Module.finrank K A + 2 := by
    have h := hL.two_mul_finrank (nondegenerate_prod_iff.mpr ⟨hndA, hndP⟩)
    rwa [Module.finrank_prod, hdimP] at h
  let l₀ : A × P := (0, x)
  have hl₀_ne : l₀ ≠ 0 := fun h ↦ hx0 (congrArg Prod.snd h)
  have horth_l₀ : (B_A.prod B_P).orthogonal (K ∙ l₀) = (⊤ : Submodule K A).prod (K ∙ x) := by
    have hspan_eq : (K ∙ l₀) = (⊥ : Submodule K A).prod (K ∙ x) := by
      ext ⟨a, p⟩
      simp only [l₀, Submodule.mem_span_singleton, Submodule.mem_prod, Submodule.mem_bot,
        Prod.smul_mk, smul_zero, Prod.mk.injEq]
      exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨h1.symm, c, h2⟩, fun ⟨ha, c, hp⟩ ↦ ⟨c, ha.symm, hp⟩⟩
    rw [hspan_eq, orthogonal_prod, orthogonal_bot, hLagX.orthogonal_eq]
  by_cases hxL : l₀ ∈ L
  · let L_A : Submodule K A := L.comap (LinearMap.inl K A P)
    have hspan_le : (K ∙ l₀) ≤ L := by rw [Submodule.span_le]; rintro _ rfl; exact hxL
    have hL_le : L ≤ (B_A.prod B_P).orthogonal (K ∙ l₀) :=
      hL.orthogonal_eq ▸ (B_A.prod B_P).orthogonal_le hspan_le
    rw [horth_l₀] at hL_le
    have hsup : L_A.map (LinearMap.inl K A P) ⊔ (K ∙ l₀) = L := by
      refine le_antisymm (sup_le (by rintro _ ⟨a, ha, rfl⟩; exact ha) hspan_le) fun u hu ↦ ?_
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hL_le hu).2
      have hu1_mem : (u.1, (0 : P)) ∈ L := by
        have heq : (u.1, (0 : P)) = u - c • l₀ := by ext <;> simp [l₀, hc]
        exact heq ▸ sub_mem hu (Submodule.smul_mem L c hxL)
      refine Submodule.mem_sup.mpr ⟨(u.1, 0), ⟨u.1, hu1_mem, rfl⟩, c • l₀,
        Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
      ext <;> simp [l₀, hc]
    have hdisj : Disjoint (L_A.map (LinearMap.inl K A P)) (K ∙ l₀) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨a, _, rfl⟩ hsp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsp
      obtain rfl : a = 0 := by simpa [l₀] using (congrArg Prod.fst hc).symm
      rfl
    have hinj_inl : Function.Injective (LinearMap.inl K A P) := fun _ _ h ↦ congrArg Prod.fst h
    have hinj_dom : Function.Injective ((LinearMap.inl K A P).domRestrict L_A) :=
      hinj_inl.comp L_A.injective_subtype
    have hmap_range : L_A.map (LinearMap.inl K A P) =
        LinearMap.range ((LinearMap.inl K A P).domRestrict L_A) := by ext; simp
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq
      (L_A.map (LinearMap.inl K A P)) (K ∙ l₀)
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hmap_range,
      LinearMap.finrank_range_of_inj hinj_dom, finrank_span_singleton hl₀_ne] at hdim_sum
    have hiso_LA : IsIsotropic B_A L_A := isIsotropic_iff_forall.mpr fun _ ha₁ _ ha₂ ↦ by
      simpa using hL.apply_eq_zero ha₁ ha₂
    exact ⟨hSymmA, hndA, ⟨L_A, hiso_LA.isLagrangian_of_two_mul_finrank_eq hndA (by omega)⟩⟩
  · have hSymmAP : (B_A.prod B_P).IsSymm := isSymm_prod_iff.mpr ⟨hSymmA, hSymmP⟩
    have hnot_le : ¬ L ≤ (B_A.prod B_P).orthogonal (K ∙ l₀) := fun hle ↦ by
      have hl₀_orth : l₀ ∈ (B_A.prod B_P).orthogonal L :=
        mem_orthogonal_iff.mpr fun u hu ↦
          hSymmAP.isRefl l₀ u
            (mem_orthogonal_iff.mp (hle hu) l₀ (Submodule.mem_span_singleton_self l₀))
      rw [hL.orthogonal_eq] at hl₀_orth
      exact hxL hl₀_orth
    let U : Submodule K (A × P) := L ⊓ (B_A.prod B_P).orthogonal (K ∙ l₀)
    have hsup_orth : L ⊔ (B_A.prod B_P).orthogonal (K ∙ l₀) = ⊤ := by
      have hcodim : Module.finrank K ((B_A.prod B_P).orthogonal (K ∙ l₀)) + 1 =
          Module.finrank K (A × P) := by
        rw [(B_A.prod B_P).finrank_orthogonal (nondegenerate_prod_iff.mpr ⟨hndA, hndP⟩),
          finrank_span_singleton hl₀_ne, Module.finrank_prod, hdimP]; omega
      obtain ⟨u, huL, hu_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      have hlt : (B_A.prod B_P).orthogonal (K ∙ l₀) <
          L ⊔ (B_A.prod B_P).orthogonal (K ∙ l₀) :=
        lt_of_le_of_ne le_sup_right fun heq ↦ hu_not (heq ▸ Submodule.mem_sup_left huL)
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
      have hle_dim := Submodule.finrank_le (L ⊔ (B_A.prod B_P).orthogonal (K ∙ l₀))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hdimU : 2 * Module.finrank K U = Module.finrank K A := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L ((B_A.prod B_P).orthogonal (K ∙ l₀))
      change Module.finrank K ↥(L ⊔ (B_A.prod B_P).orthogonal (K ∙ l₀)) +
        Module.finrank K U = _ at h
      rw [hsup_orth, finrank_top,
        (B_A.prod B_P).finrank_orthogonal (nondegenerate_prod_iff.mpr ⟨hndA, hndP⟩),
        finrank_span_singleton hl₀_ne, Module.finrank_prod, hdimP] at h; omega
    let prA : A × P →ₗ[K] A := LinearMap.fst K A P
    let L_A : Submodule K A := U.map prA
    have hinj_U : Function.Injective (prA.domRestrict U) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨u, huL, huOrth⟩ hker; apply Subtype.ext
      have hu1 : u.1 = 0 := LinearMap.mem_ker.mp hker
      rw [horth_l₀] at huOrth
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huOrth.2
      have hu_eq : u = c • l₀ := Prod.ext (by simp [hu1, l₀]) (by simp [hc, l₀])
      by_cases hc0 : c = 0
      · simp [hu_eq, hc0]
      · exact False.elim <| hxL (by
          have hmem : c⁻¹ • u ∈ L := Submodule.smul_mem L c⁻¹ huL
          rwa [hu_eq, inv_smul_smul₀ hc0] at hmem)
    have hrange_eq : L_A = LinearMap.range (prA.domRestrict U) := by ext; simp [L_A, prA]
    have hdim_LA : 2 * Module.finrank K L_A = Module.finrank K A := by
      rw [hrange_eq, LinearMap.finrank_range_of_inj hinj_U, hdimU]
    have hiso_LA : IsIsotropic B_A L_A := isIsotropic_iff_forall.mpr (by
      rintro _ ⟨u, ⟨huL, huOrth⟩, rfl⟩ _ ⟨v, ⟨hvL, hvOrth⟩, rfl⟩
      rw [horth_l₀] at huOrth hvOrth
      simpa [prod_apply, prA, hLagX.apply_eq_zero huOrth.2 hvOrth.2] using
        hL.apply_eq_zero huL hvL)
    exact ⟨hSymmA, hndA, ⟨L_A, hiso_LA.isLagrangian_of_two_mul_finrank_eq hndA hdim_LA⟩⟩

private theorem isMetabolic_cancel_aux (n : ℕ)
    {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    {B_A : BilinForm K A} (hSymmA : B_A.IsSymm) (hndA : B_A.Nondegenerate) :
    ∀ {M : Type v} [AddCommGroup M] [Module K M] [FiniteDimensional K M],
      Module.finrank K M = n →
      ∀ {B_M : BilinForm K M},
        B_M.IsMetabolic → (B_A.prod B_M).IsMetabolic → B_A.IsMetabolic := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ _ _ hdimM B_M hMetM hMetAM
    by_cases h0 : n = 0
    · have _ : Subsingleton M := Module.finrank_zero_iff.mp (hdimM.trans h0)
      exact (IsometryEquiv.prodZeroRight B_A B_M).isMetabolic_iff.mp hMetAM
    · obtain ⟨L_M, hL_M⟩ := hMetM.hasLagrangian
      have hdimLM : 2 * Module.finrank K L_M = n := hdimM ▸ hL_M.two_mul_finrank hMetM.nondegenerate
      obtain ⟨x, hxL, hx0⟩ : ∃ x ∈ L_M, x ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at hdimLM; omega
      obtain ⟨y, _, hdimP, hMetP, hLagX, hComplP⟩ := exists_metabolic_plane_of_isotropic_ne_zero
        hMetM.isSymm hMetM.nondegenerate hx0 (hL_M.apply_eq_zero hxL hxL)
      let P := Submodule.span K ({x, y} : Set M)
      let Q := B_M.orthogonal P
      have hdimP' : Module.finrank K P = 2 := hdimP
      have hComplPQ : IsCompl P Q := hComplP
      have hdimPQ := Submodule.finrank_add_eq_of_isCompl hComplPQ
      have hxP : x ∈ P := Submodule.subset_span (by simp)
      have hxP_ne : (⟨x, hxP⟩ : P) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
      have hLx_eq : (K ∙ x).comap P.subtype = K ∙ (⟨x, hxP⟩ : P) := by
        ext ⟨u, hu⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩⟩
      rw [hLx_eq] at hLagX
      let isoPQ : ((B_M.restrict Q).prod (B_M.restrict P)).IsometryEquiv B_M :=
        (IsometryEquiv.prodComm (B_M.restrict Q) (B_M.restrict P)).trans
          (IsometryEquiv.prodRestrictOrthogonal hMetM.isSymm.isRefl P hComplP)
      let isoTotal :
          ((B_A.prod (B_M.restrict Q)).prod (B_M.restrict P)).IsometryEquiv (B_A.prod B_M) :=
        (IsometryEquiv.prodAssoc B_A (B_M.restrict Q) (B_M.restrict P)).trans
          ((IsometryEquiv.refl B_A).prod isoPQ)
      have hndQ := B_M.nondegenerate_restrict_orthogonal_of_isCompl hMetM.isSymm.isRefl
        hMetM.nondegenerate hComplP
      have hMetAQ := isMetabolic_of_prod_metabolic_plane
        (isSymm_prod_iff.mpr ⟨hSymmA, hMetM.isSymm.restrict Q⟩)
        (nondegenerate_prod_iff.mpr ⟨hndA, hndQ⟩) (hMetM.isSymm.restrict P) hMetP.nondegenerate
        hxP_ne hLagX (isoTotal.isMetabolic_iff.mpr hMetAM)
      have hMetQ := isMetabolic_of_prod_metabolic_plane (hMetM.isSymm.restrict Q) hndQ
        (hMetM.isSymm.restrict P) hMetP.nondegenerate hxP_ne hLagX
        (isoPQ.isMetabolic_iff.mpr hMetM)
      exact ih (Module.finrank K Q) (by omega) rfl hMetQ hMetAQ

/-- **Metabolic cancellation (right summand)**: for any finite-dimensional nondegenerate symmetric
space `(A, B_A)` and metabolic space `(M, B_M)`, `(B_A.prod B_M)` is metabolic iff `B_A` is
metabolic. -/
theorem isMetabolic_prod_iff_of_isMetabolic_right
    {A : Type*} {M : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {B_A : BilinForm K A} {B_M : BilinForm K M}
    (hSymmA : B_A.IsSymm) (hndA : B_A.Nondegenerate) (hMetM : B_M.IsMetabolic) :
    (B_A.prod B_M).IsMetabolic ↔ B_A.IsMetabolic :=
  ⟨isMetabolic_cancel_aux (Module.finrank K M) hSymmA hndA rfl hMetM,
    fun hMetA ↦ hMetA.prod hMetM⟩

/-- **Metabolic cancellation (left summand)**: if `(M, B_M)` is metabolic and `(A, B_A)` is
finite-dimensional nondegenerate symmetric, `(B_M.prod B_A)` is metabolic iff `B_A` is metabolic. -/
theorem isMetabolic_prod_iff_of_isMetabolic_left
    {A : Type*} {M : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {B_A : BilinForm K A} {B_M : BilinForm K M}
    (hMetM : B_M.IsMetabolic) (hSymmA : B_A.IsSymm) (hndA : B_A.Nondegenerate) :
    (B_M.prod B_A).IsMetabolic ↔ B_A.IsMetabolic :=
  (IsometryEquiv.prodComm B_M B_A).isMetabolic_iff.trans
    (isMetabolic_prod_iff_of_isMetabolic_right hSymmA hndA hMetM)

/-- **Milnor–Husemoller uniqueness of the anisotropic core (opposite-form criterion)**: for
anisotropic spaces `(A₁, B₁)` and `(A₂, B₂)` with `B₂` symmetric over a field `K`,
`(B₁.prod (-B₂)).IsMetabolic` holds if and only if `B₁` and `B₂` are isometric. -/
theorem isMetabolic_prod_neg_iff_equivalent_of_isAnisotropic
    {A₁ A₂ : Type*} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂]
    {B₁ : BilinForm K A₁} {B₂ : BilinForm K A₂}
    (hAniso₁ : B₁.IsAnisotropic) (hSymm₂ : B₂.IsSymm) (hAniso₂ : B₂.IsAnisotropic) :
    (B₁.prod (-B₂)).IsMetabolic ↔ Nonempty (B₁.IsometryEquiv B₂) := by
  refine ⟨fun hMet ↦ ?_, fun ⟨e⟩ ↦
    (e.prod (IsometryEquiv.refl (-B₂))).isMetabolic_iff.mpr
      (isMetabolic_prod_neg hSymm₂ hAniso₂.nondegenerate)⟩
  obtain ⟨L, hL⟩ := hMet.hasLagrangian
  have hdimL : 2 * Module.finrank K L = Module.finrank K A₁ + Module.finrank K A₂ := by
    rw [← Module.finrank_prod]; exact hL.two_mul_finrank hMet.nondegenerate
  let p₁ : L →ₗ[K] A₁ := (LinearMap.fst K A₁ A₂).domRestrict L
  let p₂ : L →ₗ[K] A₂ := (LinearMap.snd K A₁ A₂).domRestrict L
  have hp₁_inj : Function.Injective p₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a₁, a₂⟩, hmem⟩ hker
    have ha₁ : a₁ = 0 := LinearMap.mem_ker.mp hker
    exact Subtype.ext (Prod.ext ha₁ (hAniso₂ a₂ (by simpa [ha₁] using hL.apply_eq_zero hmem hmem)))
  have hp₂_inj : Function.Injective p₂ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨⟨a₁, a₂⟩, hmem⟩ hker
    have ha₂ : a₂ = 0 := LinearMap.mem_ker.mp hker
    exact Subtype.ext (Prod.ext (hAniso₁ a₁ (by simpa [ha₂] using hL.apply_eq_zero hmem hmem)) ha₂)
  have hle₁ := LinearMap.finrank_le_finrank_of_injective hp₁_inj
  have hle₂ := LinearMap.finrank_le_finrank_of_injective hp₂_inj
  let e₁ : L ≃ₗ[K] A₁ := p₁.linearEquivOfInjective hp₁_inj (by omega)
  let e₂ : L ≃ₗ[K] A₂ := p₂.linearEquivOfInjective hp₂_inj (by omega)
  refine ⟨⟨e₁.symm.trans e₂, fun x y ↦ ?_⟩⟩
  let u := e₁.symm x; let v := e₁.symm y
  have huv : (B₁.prod (-B₂)) u v = 0 := hL.apply_eq_zero u.2 v.2
  have hu1 : (u : A₁ × A₂).1 = x := e₁.apply_symm_apply x
  have hv1 : (v : A₁ × A₂).1 = y := e₁.apply_symm_apply y
  simp only [prod_apply, LinearMap.neg_apply, hu1, hv1] at huv
  exact (add_neg_eq_zero.mp huv).symm

/-- **Milnor–Husemoller uniqueness of the anisotropic core (metabolic stabilization)**: for
anisotropic symmetric spaces `(A₁, B₁)` and `(A₂, B₂)` (`A₁, A₂ : Type v`) over a field `K`,
there exist metabolic spaces `(M₁, B_M₁)` and `(M₂, B_M₂)` (`M₁, M₂ : Type v`) with
`B₁.prod B_M₁ ≅ B₂.prod B_M₂` iff `B₁ ≅ B₂`. -/
theorem exists_metabolic_prod_equivalent_iff_equivalent_of_isAnisotropic
    {A₁ A₂ : Type v} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂]
    {B₁ : BilinForm K A₁} {B₂ : BilinForm K A₂}
    (hSymm₁ : B₁.IsSymm) (hAniso₁ : B₁.IsAnisotropic)
    (hSymm₂ : B₂.IsSymm) (hAniso₂ : B₂.IsAnisotropic) :
    (∃ (M₁ M₂ : Type v) (_ : AddCommGroup M₁) (_ : Module K M₁) (_ : FiniteDimensional K M₁)
        (_ : AddCommGroup M₂) (_ : Module K M₂) (_ : FiniteDimensional K M₂)
        (B_M₁ : BilinForm K M₁) (B_M₂ : BilinForm K M₂),
        B_M₁.IsMetabolic ∧ B_M₂.IsMetabolic ∧
          Nonempty ((B₁.prod B_M₁).IsometryEquiv (B₂.prod B_M₂))) ↔
      Nonempty (B₁.IsometryEquiv B₂) := by
  refine ⟨fun ⟨M₁, M₂, _, _, _, _, _, _, B_M₁, B_M₂, hM₁, hM₂, ⟨e⟩⟩ ↦ ?_,
    fun ⟨e⟩ ↦ ⟨(⊥ : Submodule K A₁), (⊥ : Submodule K A₂),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      0, 0, isMetabolic_of_subsingleton 0, isMetabolic_of_subsingleton 0,
      ⟨(IsometryEquiv.prodZeroRight B₁ 0).trans
        (e.trans (IsometryEquiv.prodZeroRight B₂ 0).symm)⟩⟩⟩
  have hRHS_reassoc : (((B₂.prod B_M₂).prod ((-B₂).prod (-B_M₁)))).Equivalent
      ((B₂.prod (-B₂)).prod (B_M₂.prod (-B_M₁))) :=
    ⟨((IsometryEquiv.prodAssoc B₂ B_M₂ ((-B₂).prod (-B_M₁))).trans
        ((IsometryEquiv.refl B₂).prod (IsometryEquiv.prodLeftComm B_M₂ (-B₂) (-B_M₁)))).trans
      (IsometryEquiv.prodAssoc B₂ (-B₂) (B_M₂.prod (-B_M₁))).symm⟩
  have hLHS_reassoc : ((B₁.prod (-B₂)).prod (B_M₁.prod (-B_M₁))).Equivalent
      ((B₁.prod B_M₁).prod ((-B₂).prod (-B_M₁))) :=
    ⟨((IsometryEquiv.prodAssoc B₁ (-B₂) (B_M₁.prod (-B_M₁))).trans
        ((IsometryEquiv.refl B₁).prod (IsometryEquiv.prodLeftComm (-B₂) B_M₁ (-B_M₁)))).trans
      (IsometryEquiv.prodAssoc B₁ B_M₁ ((-B₂).prod (-B_M₁))).symm⟩
  have hAdd_equiv : ((B₁.prod B_M₁).prod ((-B₂).prod (-B_M₁))).Equivalent
      ((B₂.prod B_M₂).prod ((-B₂).prod (-B_M₁))) :=
    ⟨e.prod (IsometryEquiv.refl ((-B₂).prod (-B_M₁)))⟩
  have hLHS_met : ((B₁.prod (-B₂)).prod (B_M₁.prod (-B_M₁))).IsMetabolic :=
    (hLHS_reassoc.trans (hAdd_equiv.trans hRHS_reassoc)).isMetabolic_iff.mpr
      ((isMetabolic_prod_neg hSymm₂ hAniso₂.nondegenerate).prod (hM₂.prod hM₁.neg))
  have hCore_met : (B₁.prod (-B₂)).IsMetabolic :=
    (isMetabolic_prod_iff_of_isMetabolic_right
      (isSymm_prod_iff.mpr ⟨hSymm₁, isSymm_neg.mpr hSymm₂⟩)
      (nondegenerate_prod_iff.mpr
        ⟨hAniso₁.nondegenerate, TauCeti.BilinForm.nondegenerate_neg_iff.mpr hAniso₂.nondegenerate⟩)
      (isMetabolic_prod_neg hM₁.isSymm hM₁.nondegenerate)).mp hLHS_met
  exact (isMetabolic_prod_neg_iff_equivalent_of_isAnisotropic hAniso₁ hSymm₂ hAniso₂).mp hCore_met

/-- **Milnor–Husemoller uniqueness of the anisotropic core (stabilization vs. opposite form)**:
for anisotropic symmetric spaces `(A₁, B₁)` and `(A₂, B₂)` (`A₁, A₂ : Type v`) over `K`, there
exist metabolic spaces `(M₁, B_M₁)` and `(M₂, B_M₂)` (`M₁, M₂ : Type v`) with
`B₁.prod B_M₁ ≅ B₂.prod B_M₂` if and only if `(B₁.prod (-B₂)).IsMetabolic`. -/
theorem exists_metabolic_prod_equivalent_iff_isMetabolic_prod_neg_of_isAnisotropic
    {A₁ A₂ : Type v} [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup A₂] [Module K A₂] [FiniteDimensional K A₂]
    {B₁ : BilinForm K A₁} {B₂ : BilinForm K A₂}
    (hSymm₁ : B₁.IsSymm) (hAniso₁ : B₁.IsAnisotropic)
    (hSymm₂ : B₂.IsSymm) (hAniso₂ : B₂.IsAnisotropic) :
    (∃ (M₁ M₂ : Type v) (_ : AddCommGroup M₁) (_ : Module K M₁) (_ : FiniteDimensional K M₁)
        (_ : AddCommGroup M₂) (_ : Module K M₂) (_ : FiniteDimensional K M₂)
        (B_M₁ : BilinForm K M₁) (B_M₂ : BilinForm K M₂),
        B_M₁.IsMetabolic ∧ B_M₂.IsMetabolic ∧
          Nonempty ((B₁.prod B_M₁).IsometryEquiv (B₂.prod B_M₂))) ↔
      (B₁.prod (-B₂)).IsMetabolic :=
  (exists_metabolic_prod_equivalent_iff_equivalent_of_isAnisotropic
    hSymm₁ hAniso₁ hSymm₂ hAniso₂).trans
    (isMetabolic_prod_neg_iff_equivalent_of_isAnisotropic hAniso₁ hSymm₂ hAniso₂).symm

end CancellationAndUniqueness

end LinearMap.BilinForm
