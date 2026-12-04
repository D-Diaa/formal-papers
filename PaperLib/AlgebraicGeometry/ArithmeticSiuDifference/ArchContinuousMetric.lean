module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.AnalyticEvalNorm

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Continuous Archimedean Metrics on Invertible Sheaves

For a normed field `K` (including Archimedean fields `ℝ` and `ℂ`) and a `K`-scheme `X`, this module
develops continuous metrics on invertible sheaves `L : InvertibleSheaf X` over the analytification
`X.Analytification K`:

1. **`ArchContinuousMetric K L`**: section norms `‖s‖(p)` on `L` over `X.Analytification K`, with
   automatic pointwise triangle inequality `norm_add_le`, `norm_zero`, `norm_neg`, `norm_sub_le`,
   `norm_sum_le`, `norm_base_smul`, and exact zero-locus characterization `norm_pos_iff`.
2. **Basic metric constructions and potentials**: `trivialMetric` on `InvertibleSheaf.trivial X`,
   transport `ofIso`, potential twists `twist` and `constTwist`, relative continuous potential
   `relPotential : C(X.Analytification K, ℝ)`, lattice order `PartialOrder`/`Lattice`, uniform
   metric distance `metricDist`, `boundedSections`, `smallSections`, `truncateBySection`, and
   Zariski gluing `ofLocalBasis`.

## Main declarations

- `AlgebraicGeometry.ArchContinuousMetric`: continuous metric structure and basic API.
- `AlgebraicGeometry.ArchContinuousMetric.trivialMetric`, `ofIso`, `twist`, `constTwist`.
- `AlgebraicGeometry.ArchContinuousMetric.relPotential`, `metricDist`, `boundedSections`,
  `smallSections`, `truncateBySection`, `ofLocalBasis`.
-/

public section

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-- A continuous Archimedean metric on an invertible sheaf `L : InvertibleSheaf X` over the
`K`-analytification `X.Analytification K` of a `K`-scheme `X`. -/
structure ArchContinuousMetric (K : Type u) [NormedField K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] (L : InvertibleSheaf X) where
  /-- Pointwise norm `‖s‖(p)` of a local section `s ∈ Γ(L.obj, U)`, totalized to `0` off `U`. -/
  norm : ∀ (U : X.Opens), Γ(L.obj, U) → X.Analytification K → ℝ
  /-- Section norms are everywhere nonnegative. -/
  norm_nonneg : ∀ U s p, 0 ≤ norm U s p
  /-- Section norms vanish outside the open domain `U`. -/
  norm_of_notMem : ∀ U s p, p.toScheme ∉ U → norm U s p = 0
  /-- Compatibility with restriction to smaller open sets `V ≤ U`. -/
  norm_res : ∀ {U V : X.Opens} (h : V ≤ U) (s : Γ(L.obj, U)) (p : X.Analytification K),
    p.toScheme ∈ V → norm V (L.obj.presheaf.map (homOfLE h).op s) p = norm U s p
  /-- Compatibility with multiplication by regular functions. -/
  norm_smul : ∀ (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (p : X.Analytification K),
    norm U (r • s) p = p.evalNorm U r * norm U s p
  /-- Strict positivity on the nonvanishing locus of a local section. -/
  norm_pos_of_mem_nonvanishingLocus : ∀ (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.Analytification K), p.toScheme ∈ L.obj.nonvanishingLocus s → 0 < norm U s p
  /-- Continuity of `p ↦ ‖s‖(p)` on the open locus `{p | p.toScheme ∈ U}`. -/
  continuousOn_norm : ∀ (U : X.Opens) (s : Γ(L.obj, U)),
    ContinuousOn (norm U s) {p | p.toScheme ∈ U}

namespace ArchContinuousMetric

/-- Canonical trivial continuous metric on `InvertibleSheaf.trivial X`. -/
@[expose] noncomputable def trivialMetric (K : Type u) [NormedField K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : ArchContinuousMetric K (InvertibleSheaf.trivial X) where
  norm U s p :=
    p.evalNorm U (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s)
  norm_nonneg _ _ p := p.evalNorm_nonneg _ _
  norm_of_notMem _ _ _ hp := Scheme.Analytification.evalNorm_of_notMem _ hp
  norm_res {U V} h s p hp := by
    have hnat : (show Γ(X, V) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app V
        ((InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE h).op s)) =
        X.presheaf.map (homOfLE h).op
          (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) :=
      (InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.naturality_apply (homOfLE h).op s
    rw [hnat, Scheme.Analytification.evalNorm_res h _ hp]
  norm_smul U r s p := by
    have hsm : (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (r • s)) =
        r * (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) := by
      rw [Scheme.Modules.Hom.app_smul]; rfl
    rw [hsm, Scheme.Analytification.evalNorm_mul]
  norm_pos_of_mem_nonvanishingLocus U s p hp := by
    refine Scheme.Analytification.evalNorm_pos_of_mem_basicOpen _ ?_
    rw [← Scheme.Modules.nonvanishingLocus_unit]
    change p.toScheme ∈ (𝟙_ X.Modules).nonvanishingLocus
      ((InvertibleSheaf.trivialObjIsoUnit X).hom.app U s)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X) s]
  continuousOn_norm U _ := Scheme.Analytification.continuousOn_evalNorm U _

section BasicAPI

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {L L₁ L₂ L₃ : InvertibleSheaf X}

/-- Existence of a local frame section of an invertible sheaf around any scheme point. -/
theorem exists_local_nonvanishing_section (M : InvertibleSheaf X) (x : X) :
    ∃ (V : X.Opens) (s : Γ(M.obj, V)), x ∈ V ∧ V ≤ M.obj.nonvanishingLocus s := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  exact ⟨V, Scheme.Modules.trivializationGenerator M.obj t, hxV,
    by rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]⟩

/-- Local coordinate factorization of a section vanishing at `x`. -/
theorem exists_vanishing_coord {M : InvertibleSheaf X} {U : X.Opens} {s : Γ(M.obj, U)}
    {x : X} (hx : x ∉ M.obj.nonvanishingLocus s) :
    ∃ (V : X.Opens) (r : Γ(X, U ⊓ V)) (g : Γ(M.obj, U ⊓ V)),
      x ∈ V ∧ x ∉ X.basicOpen r ∧
        M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op s = r • g := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  let s' := M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op s
  let r := Scheme.Modules.trivializationCoordinate M.obj t (homOfLE inf_le_right) s'
  refine ⟨V, r, M.obj.presheaf.map (homOfLE inf_le_right).op
    (Scheme.Modules.trivializationGenerator M.obj t), hxV, ?_,
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M.obj t _ s'⟩
  rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen t _ s', Scheme.Modules.nonvanishingLocus_map]
  exact fun h ↦ hx h.2

/-- Norm formula for `trivialMetric`. -/
@[simp, grind =] theorem trivialMetric_norm (U : X.Opens)
    (s : Γ((InvertibleSheaf.trivial X).obj, U)) (p : X.Analytification K) :
    (trivialMetric K X).norm U s p =
      p.evalNorm U (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) := rfl

/-- On `(trivialObjIsoUnit X).inv.app ⊤ 1`, `trivialMetric` takes the constant value `1`. -/
theorem trivialMetric_norm_one (p : X.Analytification K) :
    (trivialMetric K X).norm ⊤ ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))) p =
      1 := by
  rw [trivialMetric_norm]
  change p.evalNorm ⊤ ((InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
    ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)))) = 1
  have h1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
      ((InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(X, ⊤)) := by
    have hcomp := congrArg (fun φ : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ φ.app ⊤ (1 : Γ(X, ⊤)))
      (InvertibleSheaf.trivialObjIsoUnit X).inv_hom_id
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hcomp
    exact hcomp
  rw [h1, Scheme.Analytification.evalNorm_one (Opens.mem_top p.toScheme)]

/-- Extensionality for Archimedean continuous metrics. -/
@[ext] theorem ext {m₁ m₂ : ArchContinuousMetric K L}
    (h : ∀ U s p, m₁.norm U s p = m₂.norm U s p) : m₁ = m₂ := by
  rcases m₁ with ⟨_, _⟩; rcases m₂ with ⟨_, _⟩; congr; funext U s p; exact h U s p

/-- The zero section on any open set has norm `0` everywhere. -/
@[simp, grind =] theorem norm_zero (m : ArchContinuousMetric K L) (U : X.Opens)
    (p : X.Analytification K) : m.norm U 0 p = 0 := by
  rw [← zero_smul Γ(X, U) (0 : Γ(L.obj, U)), m.norm_smul,
    Scheme.Analytification.evalNorm_zero, zero_mul]

/-- A local section has norm `0` at every point outside its nonvanishing locus. -/
theorem norm_eq_zero_of_notMem_nonvanishingLocus (m : ArchContinuousMetric K L) {U : X.Opens}
    {s : Γ(L.obj, U)} {p : X.Analytification K} (hp : p.toScheme ∉ L.obj.nonvanishingLocus s) :
    m.norm U s p = 0 := by
  by_cases hpU : p.toScheme ∈ U
  · obtain ⟨V, r, g, hpV, hnr, hres⟩ := exists_vanishing_coord hp
    rw [← m.norm_res inf_le_left s p ⟨hpU, hpV⟩, hres, m.norm_smul,
      Scheme.Analytification.evalNorm_eq_zero_of_notMem_basicOpen r hnr, zero_mul]
  · exact m.norm_of_notMem U s p hpU

/-- A local section has strictly positive norm at `p` iff `p.toScheme` lies in its
nonvanishing locus. -/
theorem norm_pos_iff (m : ArchContinuousMetric K L) {U : X.Opens} {s : Γ(L.obj, U)}
    {p : X.Analytification K} :
    0 < m.norm U s p ↔ p.toScheme ∈ L.obj.nonvanishingLocus s :=
  ⟨fun hpos ↦ by by_contra hp; exact hpos.ne' (m.norm_eq_zero_of_notMem_nonvanishingLocus hp),
    m.norm_pos_of_mem_nonvanishingLocus U s p⟩

/-- A local section vanishes in norm at `p` iff `p.toScheme ∉ L.obj.nonvanishingLocus s`. -/
theorem norm_eq_zero_iff_notMem_nonvanishingLocus (m : ArchContinuousMetric K L) {U : X.Opens}
    {s : Γ(L.obj, U)} {p : X.Analytification K} :
    m.norm U s p = 0 ↔ p.toScheme ∉ L.obj.nonvanishingLocus s := by
  rw [← m.norm_pos_iff, not_lt, le_antisymm_iff]
  exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h ↦ ⟨h, m.norm_nonneg U s p⟩⟩

/-- Every `ArchContinuousMetric` automatically satisfies the triangle inequality at each point. -/
theorem norm_add_le (m : ArchContinuousMetric K L) (U : X.Opens) (s t : Γ(L.obj, U))
    (p : X.Analytification K) : m.norm U (s + t) p ≤ m.norm U s p + m.norm U t p := by
  by_cases hpU : p.toScheme ∈ U
  · obtain ⟨V, e, hpV, he⟩ := exists_local_nonvanishing_section L p.toScheme
    let W : X.Opens := U ⊓ V
    have hW_nv : W ≤ L.obj.nonvanishingLocus
        (L.obj.presheaf.map (homOfLE inf_le_right : W ⟶ V).op e) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (inf_le_right.trans he)
    obtain ⟨r₁, hr₁⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW_nv
      (L.obj.presheaf.map (homOfLE inf_le_left : W ⟶ U).op s)
    obtain ⟨r₂, hr₂⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW_nv
      (L.obj.presheaf.map (homOfLE inf_le_left : W ⟶ U).op t)
    dsimp only at hr₁ hr₂
    have hst : L.obj.presheaf.map (homOfLE inf_le_left : W ⟶ U).op (s + t) =
        (r₁ + r₂) • L.obj.presheaf.map (homOfLE inf_le_right : W ⟶ V).op e := by
      rw [map_add, add_smul, hr₁, hr₂]
    have hpW : p.toScheme ∈ W := ⟨hpU, hpV⟩
    rw [← m.norm_res inf_le_left (s + t) p hpW, hst, m.norm_smul,
      ← m.norm_res inf_le_left s p hpW, ← hr₁, m.norm_smul,
      ← m.norm_res inf_le_left t p hpW, ← hr₂, m.norm_smul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (p.evalNorm_add_le W r₁ r₂) (m.norm_nonneg W _ p)
  · rw [m.norm_of_notMem U _ p hpU, m.norm_of_notMem U s p hpU, m.norm_of_notMem U t p hpU,
      add_zero]

/-- Negation invariance for `ArchContinuousMetric`. -/
@[simp, grind =] theorem norm_neg (m : ArchContinuousMetric K L) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.Analytification K) : m.norm U (-s) p = m.norm U s p := by
  by_cases hpU : p.toScheme ∈ U
  · rw [← neg_one_smul Γ(X, U) s, m.norm_smul, Scheme.Analytification.evalNorm_neg,
      Scheme.Analytification.evalNorm_one hpU, one_mul]
  · rw [m.norm_of_notMem U _ p hpU, m.norm_of_notMem U s p hpU]

/-- Subtraction triangle inequality for `ArchContinuousMetric`. -/
theorem norm_sub_le (m : ArchContinuousMetric K L) (U : X.Opens) (s t : Γ(L.obj, U))
    (p : X.Analytification K) : m.norm U (s - t) p ≤ m.norm U s p + m.norm U t p := by
  rw [sub_eq_add_neg]; exact (m.norm_add_le U s (-t) p).trans_eq (by rw [m.norm_neg])

/-- Reverse triangle inequality for `ArchContinuousMetric`. -/
theorem abs_norm_sub_norm_le (m : ArchContinuousMetric K L) (U : X.Opens) (s t : Γ(L.obj, U))
    (p : X.Analytification K) : |m.norm U s p - m.norm U t p| ≤ m.norm U (s - t) p := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := m.norm_add_le U (s - t) t p
    rw [sub_add_cancel] at h; linarith
  · have h := m.norm_add_le U (t - s) s p
    rw [sub_add_cancel, ← neg_sub s t, m.norm_neg] at h; linarith

/-- Finite sum triangle inequality for `ArchContinuousMetric`. -/
theorem norm_sum_le {ι : Type*} (m : ArchContinuousMetric K L) (t : Finset ι) (U : X.Opens)
    (f : ι → Γ(L.obj, U)) (p : X.Analytification K) :
    m.norm U (∑ i ∈ t, f i) p ≤ ∑ i ∈ t, m.norm U (f i) p := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (m.norm_add_le U (f a) (∑ i ∈ t, f i) p).trans (add_le_add le_rfl ih)

/-- Scaling a global section by `c : K` scales its norm by `‖c‖`. -/
theorem norm_base_smul (m : ArchContinuousMetric K L) (c : K) (s : Γ(L.obj, ⊤))
    (p : X.Analytification K) : m.norm ⊤ (c • s) p = ‖c‖ * m.norm ⊤ s p := by
  rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
    m.norm_smul, Scheme.Analytification.evalNorm_baseRingToStructurePresheaf c (Opens.mem_top _)]

private theorem norm_ratio_eq (m₁ m₂ : ArchContinuousMetric K L) {U₁ U₂ : X.Opens}
    {s₁ : Γ(L.obj, U₁)} {s₂ : Γ(L.obj, U₂)} {p : X.Analytification K}
    (h₁ : p.toScheme ∈ L.obj.nonvanishingLocus s₁)
    (h₂ : p.toScheme ∈ L.obj.nonvanishingLocus s₂) :
    m₁.norm U₁ s₁ p / m₂.norm U₁ s₁ p = m₁.norm U₂ s₂ p / m₂.norm U₂ s₂ p := by
  let W : X.Opens := L.obj.nonvanishingLocus s₁ ⊓ L.obj.nonvanishingLocus s₂
  have hW₁ : W ≤ U₁ := inf_le_left.trans (L.obj.nonvanishingLocus_le s₁)
  have hW₂ : W ≤ U₂ := inf_le_right.trans (L.obj.nonvanishingLocus_le s₂)
  obtain ⟨r, hr⟩ := ((Scheme.Modules.le_nonvanishingLocus_iff s₁ (homOfLE hW₁)).mp
    inf_le_left W (𝟙 W)).2 (L.obj.presheaf.map (homOfLE hW₂).op s₂)
  have hfac (m : ArchContinuousMetric K L) :
      m.norm U₂ s₂ p = p.evalNorm W r * m.norm U₁ s₁ p := by
    rw [← m.norm_res hW₂ s₂ p ⟨h₁, h₂⟩, ← hr, Category.id_comp, m.norm_smul,
      m.norm_res hW₁ s₁ p ⟨h₁, h₂⟩]
  have hrne : p.evalNorm W r ≠ 0 := fun h0 ↦ by
    have hpos := m₁.norm_pos_of_mem_nonvanishingLocus U₂ s₂ p h₂
    rw [hfac m₁, h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  rw [hfac m₁, hfac m₂, mul_div_mul_left _ _ hrne]

/-- Transport of a continuous metric along an isomorphism `e : L₁ ≅ L₂`. -/
@[expose] noncomputable def ofIso (e : L₁ ≅ L₂) (m : ArchContinuousMetric K L₁) :
    ArchContinuousMetric K L₂ where
  norm U s p := m.norm U (e.inv.hom.app U s) p
  norm_nonneg U _ p := m.norm_nonneg U _ p
  norm_of_notMem U _ p hp := m.norm_of_notMem U _ p hp
  norm_res h s p hp := by
    have hnat : e.inv.hom.app _ (L₂.obj.presheaf.map (homOfLE h).op s) =
        L₁.obj.presheaf.map (homOfLE h).op (e.inv.hom.app _ s) :=
      e.inv.hom.mapPresheaf.naturality_apply (homOfLE h).op s
    rw [hnat, m.norm_res h _ p hp]
  norm_smul U r s p := by rw [Scheme.Modules.Hom.app_smul, m.norm_smul]
  norm_pos_of_mem_nonvanishingLocus U s p hp := by
    refine m.norm_pos_of_mem_nonvanishingLocus U _ p ?_
    let e' : L₂.obj ≅ L₁.obj :=
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e).symm
    change p.toScheme ∈ L₁.obj.nonvanishingLocus (e'.hom.app U s)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app e' s]
  continuousOn_norm U _ := m.continuousOn_norm U _

/-- Norm formula for `m.ofIso e`. -/
@[simp, grind =] theorem ofIso_norm (e : L₁ ≅ L₂) (m : ArchContinuousMetric K L₁) (U : X.Opens)
    (s : Γ(L₂.obj, U)) (p : X.Analytification K) :
    (m.ofIso e).norm U s p = m.norm U (e.inv.hom.app U s) p := rfl

/-- Transport along the identity isomorphism is trivial. -/
@[simp, grind =] theorem ofIso_refl (m : ArchContinuousMetric K L₁) :
    m.ofIso (Iso.refl L₁) = m := by
  ext U s p; rfl

/-- Transport respects composition of isomorphisms. -/
@[simp, grind =] theorem ofIso_trans (e₁ : L₁ ≅ L₂) (e₂ : L₂ ≅ L₃)
    (m : ArchContinuousMetric K L₁) :
    m.ofIso (e₁ ≪≫ e₂) = (m.ofIso e₁).ofIso e₂ := by
  ext U s p; rfl

/-- Inverse transport recovers the original metric. -/
@[simp, grind =] theorem ofIso_symm_ofIso (e : L₁ ≅ L₂) (m : ArchContinuousMetric K L₁) :
    (m.ofIso e).ofIso e.symm = m := by
  rw [← ofIso_trans, Iso.self_symm_id, ofIso_refl]

/-- Potential twist `m.twist φ` scaling section norms by `Real.exp (-φ p)`. -/
@[expose] noncomputable def twist (m : ArchContinuousMetric K L)
    (φ : C(X.Analytification K, ℝ)) : ArchContinuousMetric K L where
  norm U s p := Real.exp (-φ p) * m.norm U s p
  norm_nonneg U s p := mul_nonneg (Real.exp_nonneg _) (m.norm_nonneg U s p)
  norm_of_notMem U s p hp := by rw [m.norm_of_notMem U s p hp, mul_zero]
  norm_res h s p hp := by rw [m.norm_res h s p hp]
  norm_smul U r s p := by rw [m.norm_smul]; ring
  norm_pos_of_mem_nonvanishingLocus U s p hp :=
    mul_pos (Real.exp_pos _) (m.norm_pos_of_mem_nonvanishingLocus U s p hp)
  continuousOn_norm U s :=
    (Real.continuous_exp.comp φ.continuous.neg).continuousOn.mul (m.continuousOn_norm U s)

/-- Norm formula for `m.twist φ`. -/
@[simp, grind =] theorem twist_norm (m : ArchContinuousMetric K L)
    (φ : C(X.Analytification K, ℝ)) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.Analytification K) :
    (m.twist φ).norm U s p = Real.exp (-φ p) * m.norm U s p := rfl

/-- Twisting by `0` leaves `m` unchanged. -/
@[simp, grind =] theorem twist_zero (m : ArchContinuousMetric K L) : m.twist 0 = m := by
  ext; simp

/-- Consecutive potential twists add their potentials. -/
@[simp, grind =] theorem twist_twist (m : ArchContinuousMetric K L)
    (φ ψ : C(X.Analytification K, ℝ)) :
    (m.twist φ).twist ψ = m.twist (φ + ψ) := by
  ext U s p
  simp only [twist_norm, ContinuousMap.add_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Constant potential twist `m.constTwist c` scaling norms by `Real.exp (-c)`. -/
@[expose] noncomputable def constTwist (m : ArchContinuousMetric K L) (c : ℝ) :
    ArchContinuousMetric K L :=
  m.twist (ContinuousMap.const _ c)

/-- Norm formula for `m.constTwist c`. -/
@[simp, grind =] theorem constTwist_norm (m : ArchContinuousMetric K L) (c : ℝ) (U : X.Opens)
    (s : Γ(L.obj, U)) (p : X.Analytification K) :
    (m.constTwist c).norm U s p = Real.exp (-c) * m.norm U s p := rfl

/-- Constant twist by `0` leaves `m` unchanged. -/
@[simp, grind =] theorem constTwist_zero (m : ArchContinuousMetric K L) :
    m.constTwist 0 = m := by
  ext; simp

/-- Consecutive constant twists add their constants. -/
@[simp, grind =] theorem constTwist_add (m : ArchContinuousMetric K L) (c₁ c₂ : ℝ) :
    (m.constTwist c₁).constTwist c₂ = m.constTwist (c₁ + c₂) := by
  dsimp only [constTwist]; rw [twist_twist]; rfl

/-- Transport `ofIso` commutes with potential twisting. -/
theorem ofIso_twist (e : L₁ ≅ L₂) (m : ArchContinuousMetric K L₁)
    (φ : C(X.Analytification K, ℝ)) : (m.twist φ).ofIso e = (m.ofIso e).twist φ := by
  ext; simp

private noncomputable def relPotentialFun (m₁ m₂ : ArchContinuousMetric K L)
    (p : X.Analytification K) : ℝ :=
  let h := exists_local_nonvanishing_section L p.toScheme
  Real.log (m₁.norm h.choose h.choose_spec.choose p / m₂.norm h.choose h.choose_spec.choose p)

private theorem relPotentialFun_eq (m₁ m₂ : ArchContinuousMetric K L) {U : X.Opens}
    {s : Γ(L.obj, U)} {p : X.Analytification K} (hp : p.toScheme ∈ L.obj.nonvanishingLocus s) :
    relPotentialFun m₁ m₂ p = Real.log (m₁.norm U s p / m₂.norm U s p) := by
  dsimp only [relPotentialFun]; set h := exists_local_nonvanishing_section L p.toScheme
  rw [norm_ratio_eq m₁ m₂ (h.choose_spec.choose_spec.2 h.choose_spec.choose_spec.1) hp]

/-- Relative continuous potential `log (‖·‖₁ / ‖·‖₂) ∈ C(X.Analytification K, ℝ)`. -/
noncomputable def relPotential (m₁ m₂ : ArchContinuousMetric K L) :
    C(X.Analytification K, ℝ) where
  toFun := relPotentialFun m₁ m₂
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro p
    obtain ⟨V, s₀, hpV, hs₀⟩ := exists_local_nonvanishing_section L p.toScheme
    have hWopen : IsOpen {q : X.Analytification K | q.toScheme ∈ V} :=
      Scheme.Analytification.continuous_toScheme.isOpen_preimage V.1 V.2
    have hcont : ContinuousOn (fun q ↦ Real.log (m₁.norm V s₀ q / m₂.norm V s₀ q))
        {q : X.Analytification K | q.toScheme ∈ V} :=
      Real.continuousOn_log.comp
        ((m₁.continuousOn_norm V s₀).div (m₂.continuousOn_norm V s₀) fun q hq ↦
          (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq)).ne')
        fun q hq ↦ (div_pos (m₁.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq))
          (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq))).ne'
    refine (hcont.continuousAt (hWopen.mem_nhds hpV)).congr ?_
    filter_upwards [hWopen.mem_nhds hpV] with q hq using (relPotentialFun_eq m₁ m₂ (hs₀ hq)).symm

/-- Formula for `m₁.relPotential m₂ p` on the nonvanishing locus of `s`. -/
theorem relPotential_apply_of_mem_nonvanishingLocus (m₁ m₂ : ArchContinuousMetric K L)
    {U : X.Opens} {s : Γ(L.obj, U)} {p : X.Analytification K}
    (hp : p.toScheme ∈ L.obj.nonvanishingLocus s) :
    m₁.relPotential m₂ p = Real.log (m₁.norm U s p / m₂.norm U s p) :=
  relPotentialFun_eq m₁ m₂ hp

/-- Twisting `m₁` by `m₁.relPotential m₂` recovers `m₂`. -/
@[simp, grind =] theorem twist_relPotential (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.twist (m₁.relPotential m₂) = m₂ := by
  ext U s p
  by_cases hp : p.toScheme ∈ L.obj.nonvanishingLocus s
  · have h₁ := m₁.norm_pos_of_mem_nonvanishingLocus U s p hp
    have h₂ := m₂.norm_pos_of_mem_nonvanishingLocus U s p hp
    rw [twist_norm, relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ hp,
      Real.exp_neg, Real.exp_log (div_pos h₁ h₂), inv_div, div_mul_cancel₀ _ h₁.ne']
  · rw [twist_norm, m₁.norm_eq_zero_of_notMem_nonvanishingLocus hp,
      m₂.norm_eq_zero_of_notMem_nonvanishingLocus hp, mul_zero]

/-- Relative potential from `m` to `m.twist φ` equals `φ`. -/
@[simp, grind =] theorem relPotential_twist (m : ArchContinuousMetric K L)
    (φ : C(X.Analytification K, ℝ)) : m.relPotential (m.twist φ) = φ := by
  ext p; obtain ⟨V, s₀, hpV, hs₀⟩ := exists_local_nonvanishing_section L p.toScheme
  have hpos := m.norm_pos_of_mem_nonvanishingLocus V s₀ p (hs₀ hpV)
  rw [relPotential_apply_of_mem_nonvanishingLocus m (m.twist φ) (hs₀ hpV), twist_norm,
    mul_comm, ← div_div, div_self hpos.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- Relative potential of a metric with itself is `0`. -/
@[simp, grind =] theorem relPotential_self (m : ArchContinuousMetric K L) :
    m.relPotential m = 0 := by
  simpa only [twist_zero] using relPotential_twist m 0

/-- Relative potentials are invariant under `ofIso`. -/
@[simp, grind =] theorem relPotential_ofIso (e : L₁ ≅ L₂) (m₁ m₂ : ArchContinuousMetric K L₁) :
    (m₁.ofIso e).relPotential (m₂.ofIso e) = m₁.relPotential m₂ := by
  have h : (m₁.ofIso e).twist (m₁.relPotential m₂) = m₂.ofIso e := by
    rw [← ofIso_twist, twist_relPotential]
  have h' := congrArg (m₁.ofIso e).relPotential h
  rw [relPotential_twist] at h'
  exact h'.symm

/-- Cocycle identity for relative potentials. -/
theorem relPotential_add_relPotential (m₁ m₂ m₃ : ArchContinuousMetric K L) :
    m₁.relPotential m₂ + m₂.relPotential m₃ = m₁.relPotential m₃ := by
  have h : m₁.twist (m₁.relPotential m₂ + m₂.relPotential m₃) = m₃ := by
    rw [← twist_twist, twist_relPotential, twist_relPotential]
  have h' := congrArg m₁.relPotential h; rwa [relPotential_twist] at h'

/-- Antisymmetry of `relPotential`. -/
theorem relPotential_symm (m₁ m₂ : ArchContinuousMetric K L) :
    m₂.relPotential m₁ = -m₁.relPotential m₂ :=
  eq_neg_of_add_eq_zero_left ((relPotential_add_relPotential m₂ m₁ m₂).trans (relPotential_self m₂))

/-- Zero relative potential characterizes equality of metrics. -/
theorem relPotential_eq_zero_iff (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.relPotential m₂ = 0 ↔ m₁ = m₂ :=
  ⟨fun h ↦ by rw [← twist_relPotential m₁ m₂, h, twist_zero], fun h ↦ h ▸ relPotential_self m₁⟩

/-- Two continuous metrics coincide if at every point `p` their norms agree on a single locally
nonvanishing section around `p`. -/
theorem eq_of_exists_norm_eq {m₁ m₂ : ArchContinuousMetric K L}
    (h : ∀ p : X.Analytification K, ∃ (V : X.Opens) (e : Γ(L.obj, V)),
      p.toScheme ∈ L.obj.nonvanishingLocus e ∧ m₁.norm V e p = m₂.norm V e p) :
    m₁ = m₂ := by
  refine (relPotential_eq_zero_iff m₁ m₂).mp ?_
  ext p
  obtain ⟨V, e, hp, heq⟩ := h p
  have hpos : 0 < m₂.norm V e p := m₂.norm_pos_of_mem_nonvanishingLocus V e p hp
  rw [relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ hp, heq, div_self hpos.ne', Real.log_one,
    ContinuousMap.zero_apply]

/-- Pointwise order on continuous metrics: `m₁ ≤ m₂ ↔ ∀ p, 0 ≤ m₁.relPotential m₂ p`. -/
instance instPartialOrder : PartialOrder (ArchContinuousMetric K L) where
  le m₁ m₂ := ∀ p, 0 ≤ m₁.relPotential m₂ p
  le_refl _ _ := by simp
  le_trans m₁ m₂ m₃ h₁₂ h₂₃ p := by
    have h := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_add_relPotential m₁ m₂ m₃)
    simp only [ContinuousMap.add_apply] at h; linarith [h₁₂ p, h₂₃ p]
  le_antisymm m₁ m₂ h₁₂ h₂₁ := (relPotential_eq_zero_iff m₁ m₂).mp <| by
    ext p; have h := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_symm m₁ m₂)
    simp only [ContinuousMap.neg_apply] at h; rw [ContinuousMap.zero_apply]; linarith [h₁₂ p, h₂₁ p]

/-- Characterization of `m₁ ≤ m₂` via nonnegativity of `relPotential`. -/
theorem le_iff_relPotential_nonneg {m₁ m₂ : ArchContinuousMetric K L} :
    m₁ ≤ m₂ ↔ ∀ p, 0 ≤ m₁.relPotential m₂ p := Iff.rfl

/-- Characterization of `m₁ ≤ m₂` as reversed pointwise norm inequality `‖·‖₂ ≤ ‖·‖₁`. -/
theorem le_iff_norm_le {m₁ m₂ : ArchContinuousMetric K L} :
    m₁ ≤ m₂ ↔ ∀ U s p, m₂.norm U s p ≤ m₁.norm U s p := by
  refine ⟨fun h U s p ↦ ?_, fun h p ↦ ?_⟩
  · rw [← twist_relPotential m₁ m₂, twist_norm]
    exact mul_le_of_le_one_left (m₁.norm_nonneg U s p)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h p)))
  · obtain ⟨V, s₀, hpV, hs₀⟩ := exists_local_nonvanishing_section L p.toScheme
    rw [relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ (hs₀ hpV)]
    exact Real.log_nonneg ((one_le_div (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ p (hs₀ hpV))).mpr
      (h V s₀ p))

/-- Constant twist by `c₁ ≤ c₂` respects the metric order. -/
theorem constTwist_mono (m : ArchContinuousMetric K L) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    m.constTwist c₁ ≤ m.constTwist c₂ :=
  le_iff_norm_le.mpr fun U s p ↦ by
    rw [constTwist_norm, constTwist_norm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h)) (m.norm_nonneg U s p)

/-- Lattice structure on `ArchContinuousMetric K L` (`sup` = min of norms, `inf` = max of norms). -/
noncomputable instance instLattice : Lattice (ArchContinuousMetric K L) where
  sup m₁ m₂ :=
    { norm := fun U s p ↦ min (m₁.norm U s p) (m₂.norm U s p)
      norm_nonneg := fun U s p ↦ le_min (m₁.norm_nonneg U s p) (m₂.norm_nonneg U s p)
      norm_of_notMem := fun U s p hp ↦ by
        rw [m₁.norm_of_notMem U s p hp, m₂.norm_of_notMem U s p hp, min_self]
      norm_res := fun h s p hp ↦ by rw [m₁.norm_res h s p hp, m₂.norm_res h s p hp]
      norm_smul := fun U r s p ↦ by
        rw [m₁.norm_smul, m₂.norm_smul, ← mul_min_of_nonneg _ _ (p.evalNorm_nonneg U r)]
      norm_pos_of_mem_nonvanishingLocus := fun U s p hp ↦
        lt_min (m₁.norm_pos_of_mem_nonvanishingLocus U s p hp)
          (m₂.norm_pos_of_mem_nonvanishingLocus U s p hp)
      continuousOn_norm := fun U s ↦ (m₁.continuousOn_norm U s).inf (m₂.continuousOn_norm U s) }
  le_sup_left _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ min_le_left _ _
  le_sup_right _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ min_le_right _ _
  sup_le _ _ _ h₁ h₂ := le_iff_norm_le.mpr fun U s p ↦
    le_min (le_iff_norm_le.mp h₁ U s p) (le_iff_norm_le.mp h₂ U s p)
  inf m₁ m₂ :=
    { norm := fun U s p ↦ max (m₁.norm U s p) (m₂.norm U s p)
      norm_nonneg := fun U s p ↦ le_max_of_le_left (m₁.norm_nonneg U s p)
      norm_of_notMem := fun U s p hp ↦ by
        rw [m₁.norm_of_notMem U s p hp, m₂.norm_of_notMem U s p hp, max_self]
      norm_res := fun h s p hp ↦ by rw [m₁.norm_res h s p hp, m₂.norm_res h s p hp]
      norm_smul := fun U r s p ↦ by
        rw [m₁.norm_smul, m₂.norm_smul, ← mul_max_of_nonneg _ _ (p.evalNorm_nonneg U r)]
      norm_pos_of_mem_nonvanishingLocus := fun U s p hp ↦
        lt_max_of_lt_left (m₁.norm_pos_of_mem_nonvanishingLocus U s p hp)
      continuousOn_norm := fun U s ↦ (m₁.continuousOn_norm U s).sup (m₂.continuousOn_norm U s) }
  inf_le_left _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ le_max_left _ _
  inf_le_right _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ le_max_right _ _
  le_inf _ _ _ h₁ h₂ := le_iff_norm_le.mpr fun U s p ↦
    max_le (le_iff_norm_le.mp h₁ U s p) (le_iff_norm_le.mp h₂ U s p)

/-- Norm formula for `m₁ ⊔ m₂`. -/
@[simp, grind =] theorem sup_norm (m₁ m₂ : ArchContinuousMetric K L) (U : X.Opens)
    (s : Γ(L.obj, U)) (p : X.Analytification K) :
    (m₁ ⊔ m₂).norm U s p = min (m₁.norm U s p) (m₂.norm U s p) := rfl

/-- Norm formula for `m₁ ⊓ m₂`. -/
@[simp, grind =] theorem inf_norm (m₁ m₂ : ArchContinuousMetric K L) (U : X.Opens)
    (s : Γ(L.obj, U)) (p : X.Analytification K) :
    (m₁ ⊓ m₂).norm U s p = max (m₁.norm U s p) (m₂.norm U s p) := rfl

/-- Uniform metric distance `⨆ p, |m₁.relPotential m₂ p|`. -/
@[expose] noncomputable def metricDist (m₁ m₂ : ArchContinuousMetric K L) : ℝ :=
  ⨆ p : X.Analytification K, |m₁.relPotential m₂ p|

/-- Unfolding lemma for `metricDist`. -/
theorem metricDist_def (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.metricDist m₂ = ⨆ p : X.Analytification K, |m₁.relPotential m₂ p| := rfl

/-- `metricDist` is nonnegative. -/
theorem metricDist_nonneg (m₁ m₂ : ArchContinuousMetric K L) : 0 ≤ m₁.metricDist m₂ :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- `metricDist m m = 0`. -/
@[simp, grind =] theorem metricDist_self (m : ArchContinuousMetric K L) : m.metricDist m = 0 := by
  simp [metricDist_def]

/-- Symmetry of `metricDist`. -/
theorem metricDist_symm (m₁ m₂ : ArchContinuousMetric K L) :
    m₁.metricDist m₂ = m₂.metricDist m₁ := by
  simp only [metricDist_def, relPotential_symm m₂ m₁, ContinuousMap.neg_apply, abs_neg]

/-- On compact `X.Analytification K`, pointwise relative potentials are bounded by `metricDist`. -/
theorem abs_relPotential_le_metricDist [CompactSpace (X.Analytification K)]
    (m₁ m₂ : ArchContinuousMetric K L) (p : X.Analytification K) :
    |m₁.relPotential m₂ p| ≤ m₁.metricDist m₂ :=
  le_ciSup (by simpa only [Set.image_univ] using
    isCompact_univ.bddAbove_image (m₁.relPotential m₂).continuous.abs.continuousOn) p

/-- Triangle inequality for `metricDist` on compact `X.Analytification K`. -/
theorem metricDist_triangle [CompactSpace (X.Analytification K)]
    (m₁ m₂ m₃ : ArchContinuousMetric K L) :
    m₁.metricDist m₃ ≤ m₁.metricDist m₂ + m₂.metricDist m₃ := by
  refine Real.iSup_le (fun p ↦ ?_) (add_nonneg (metricDist_nonneg _ _) (metricDist_nonneg _ _))
  have hcoc := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_add_relPotential m₁ m₂ m₃)
  simp only [ContinuousMap.add_apply] at hcoc
  exact hcoc ▸ (abs_add_le _ _).trans
    (add_le_add (abs_relPotential_le_metricDist m₁ m₂ p) (abs_relPotential_le_metricDist m₂ m₃ p))

/-- Global sections of `L` with pointwise norm everywhere `≤ C`. -/
@[expose] def boundedSections (m : ArchContinuousMetric K L) (C : ℝ) : Set Γ(L.obj, ⊤) :=
  {s | ∀ p : X.Analytification K, m.norm ⊤ s p ≤ C}

/-- Membership characterization for `boundedSections`. -/
@[simp, grind =] theorem mem_boundedSections_iff (m : ArchContinuousMetric K L) (C : ℝ)
    (s : Γ(L.obj, ⊤)) :
    s ∈ m.boundedSections C ↔ ∀ p : X.Analytification K, m.norm ⊤ s p ≤ C := Iff.rfl

/-- `0` belongs to `m.boundedSections C` whenever `0 ≤ C`. -/
theorem zero_mem_boundedSections (m : ArchContinuousMetric K L) {C : ℝ} (hC : 0 ≤ C) :
    (0 : Γ(L.obj, ⊤)) ∈ m.boundedSections C := fun p ↦ by
  rw [m.norm_zero]; exact hC

/-- Monotonicity of `boundedSections` in `m` and `C`. -/
theorem boundedSections_mono {m₁ m₂ : ArchContinuousMetric K L} {C₁ C₂ : ℝ} (hm : m₁ ≤ m₂)
    (hC : C₁ ≤ C₂) : m₁.boundedSections C₁ ⊆ m₂.boundedSections C₂ := fun s hs p ↦
  ((le_iff_norm_le.mp hm ⊤ s p).trans (hs p)).trans hC

/-- Global sections of `L` with pointwise norm `≤ 1`. -/
@[expose] def smallSections (m : ArchContinuousMetric K L) : Set Γ(L.obj, ⊤) :=
  m.boundedSections 1

/-- Membership characterization for `m.smallSections`. -/
@[simp, grind =] theorem mem_smallSections_iff (m : ArchContinuousMetric K L) (s : Γ(L.obj, ⊤)) :
    s ∈ m.smallSections ↔ ∀ p : X.Analytification K, m.norm ⊤ s p ≤ 1 := Iff.rfl

/-- `0 ∈ m.smallSections`. -/
@[grind .] theorem zero_mem_smallSections (m : ArchContinuousMetric K L) :
    (0 : Γ(L.obj, ⊤)) ∈ m.smallSections :=
  m.zero_mem_boundedSections zero_le_one

/-- Larger metrics in the potential order have more small global sections. -/
theorem smallSections_mono {m₁ m₂ : ArchContinuousMetric K L} (h : m₁ ≤ m₂) :
    m₁.smallSections ⊆ m₂.smallSections :=
  boundedSections_mono h le_rfl

/-- Truncation of `m` by a global section `s₀`, scaling norms by `(max 1 (m.norm ⊤ s₀ p))⁻¹`. -/
@[expose] noncomputable def truncateBySection (m : ArchContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    ArchContinuousMetric K L :=
  m.twist ⟨fun p ↦ Real.log (max 1 (m.norm ⊤ s₀ p)),
    Real.continuousOn_log.comp_continuous
      (continuous_const.max (continuousOn_univ.mp (m.continuousOn_norm ⊤ s₀)))
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'⟩

/-- Norm formula for `m.truncateBySection s₀`. -/
@[simp, grind =] theorem truncateBySection_norm (m : ArchContinuousMetric K L) (s₀ : Γ(L.obj, ⊤))
    (U : X.Opens) (s : Γ(L.obj, U)) (p : X.Analytification K) :
    (m.truncateBySection s₀).norm U s p = (max 1 (m.norm ⊤ s₀ p))⁻¹ * m.norm U s p := by
  rw [truncateBySection, twist_norm, ContinuousMap.coe_mk, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans_le (le_max_left 1 _))]

/-- Section truncation increases a metric in the pointwise order. -/
theorem le_truncateBySection (m : ArchContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    m ≤ m.truncateBySection s₀ := fun p ↦ by
  rw [truncateBySection, relPotential_twist]; exact Real.log_nonneg (le_max_left 1 _)

/-- If `m₁ ≤ m` and `s₀ ∈ m.smallSections`, then `m₁.truncateBySection s₀ ≤ m`. -/
theorem truncateBySection_le {m₁ m : ArchContinuousMetric K L} (h : m₁ ≤ m) {s₀ : Γ(L.obj, ⊤)}
    (hs₀ : s₀ ∈ m.smallSections) : m₁.truncateBySection s₀ ≤ m := by
  refine le_iff_norm_le.mpr fun U s p ↦ ?_
  have hmax_pos : 0 < max 1 (m₁.norm ⊤ s₀ p) := zero_lt_one.trans_le (le_max_left 1 _)
  rw [truncateBySection_norm, inv_mul_eq_div, le_div_iff₀' hmax_pos]
  rcases max_cases 1 (m₁.norm ⊤ s₀ p) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq, one_mul]; exact le_iff_norm_le.mp h U s p
  · rw [heq]
    have hrel := congrArg (fun m' : ArchContinuousMetric K L ↦ m'.norm U s p)
      (twist_relPotential m₁ m)
    have hrel₀ := congrArg (fun m' : ArchContinuousMetric K L ↦ m'.norm ⊤ s₀ p)
      (twist_relPotential m₁ m)
    rw [twist_norm] at hrel hrel₀
    nlinarith [hs₀ p, m₁.norm_nonneg U s p]

/-- Truncating `m` by `s₀` makes `s₀` a small section. -/
theorem mem_smallSections_truncateBySection (m : ArchContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    s₀ ∈ (m.truncateBySection s₀).smallSections := fun p ↦ by
  have hmax_pos : 0 < max 1 (m.norm ⊤ s₀ p) := zero_lt_one.trans_le (le_max_left 1 _)
  rw [truncateBySection_norm, inv_mul_eq_div, div_le_one hmax_pos]
  exact le_max_right 1 _

end BasicAPI

/-! #### Gluing from Local Nonvanishing Frames -/

private lemma le_nonvanishingLocus_res {Y : Scheme.{u}} (M : InvertibleSheaf Y) {V W : Y.Opens}
    (h : W ≤ V) {g : Γ(M.obj, V)} (hg : V ≤ M.obj.nonvanishingLocus g) :
    W ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map (homOfLE h).op g) := by
  rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (h.trans hg)

private noncomputable def localCoord {Y : Scheme.{u}} (M : InvertibleSheaf Y) {V : Y.Opens}
    (g : Γ(M.obj, V)) (hg : V ≤ M.obj.nonvanishingLocus g) {U : Y.Opens} (s : Γ(M.obj, U)) :
    Γ(Y, U ⊓ V) :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (le_nonvanishingLocus_res M (inf_le_right : U ⊓ V ≤ V) hg)
    (M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op s)).choose

private theorem localCoord_spec {Y : Scheme.{u}} (M : InvertibleSheaf Y) {V : Y.Opens}
    (g : Γ(M.obj, V)) (hg : V ≤ M.obj.nonvanishingLocus g) {U : Y.Opens} (s : Γ(M.obj, U)) :
    localCoord M g hg s • M.obj.presheaf.map (homOfLE inf_le_right : U ⊓ V ⟶ V).op g =
      M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op s :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (le_nonvanishingLocus_res M (inf_le_right : U ⊓ V ≤ V) hg)
    (M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V ⟶ U).op s)).choose_spec

section OfLocalBasis

variable {K : Type u} [NormedField K] {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))]
  (M : InvertibleSheaf Y) {ι : Type*}
  (V : ι → Y.Opens) (hcov : ∀ y : Y, ∃ i, y ∈ V i) (g : ∀ i, Γ(M.obj, V i))
  (hgen : ∀ i, V i ≤ M.obj.nonvanishingLocus (g i)) (ν : ι → Y.Analytification K → ℝ)
  (hpos : ∀ i p, p.toScheme ∈ V i →
    0 < ν i p) (hcont : ∀ i, ContinuousOn (ν i) {p | p.toScheme ∈ V i})
  (hcoc : ∀ i j (W : Y.Opens) (hi : W ≤ V i) (hj : W ≤ V j) (u : Γ(Y, W))
    (p : Y.Analytification K), p.toScheme ∈ W →
    u • M.obj.presheaf.map (homOfLE hi).op (g i) = M.obj.presheaf.map (homOfLE hj).op (g j) →
    ν j p = p.evalNorm W u * ν i p)

include hcoc in
private theorem ofLocalBasis_indep {U : Y.Opens} (s : Γ(M.obj, U))
    {p : Y.Analytification K} (hpU : p.toScheme ∈ U) {i j : ι}
    (hpi : p.toScheme ∈ V i) (hpj : p.toScheme ∈ V j) :
    p.evalNorm (U ⊓ V i) (localCoord M (g i) (hgen i) s) * ν i p =
      p.evalNorm (U ⊓ V j) (localCoord M (g j) (hgen j) s) * ν j p := by
  let W : Y.Opens := U ⊓ V i ⊓ V j
  have hWi : W ≤ V i := inf_le_left.trans inf_le_right
  have hgW := le_nonvanishingLocus_res M hWi (hgen i)
  obtain ⟨u, hu⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hgW
    (M.obj.presheaf.map (homOfLE inf_le_right : W ⟶ V j).op (g j))
  dsimp only at hu; have hWUj : W ≤ U ⊓ V j := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hreq : Y.presheaf.map (homOfLE hWUj).op (localCoord M (g j) (hgen j) s) * u =
      Y.presheaf.map (homOfLE inf_le_left).op (localCoord M (g i) (hgen i) s) := by
    apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus hgW; dsimp only; rw [mul_smul, hu]
    have hsi := congrArg (M.obj.presheaf.map (homOfLE inf_le_left : W ⟶ U ⊓ V i).op)
      (localCoord_spec M (g i) (hgen i) s)
    have hsj := congrArg (M.obj.presheaf.map (homOfLE hWUj).op) (localCoord_spec M (g j) (hgen j) s)
    simp only [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp] at hsi hsj
    exact hsj.trans hsi.symm
  have hpW : p.toScheme ∈ W := ⟨⟨hpU, hpi⟩, hpj⟩
  rw [← Scheme.Analytification.evalNorm_res inf_le_left _ hpW, ← hreq,
    Scheme.Analytification.evalNorm_mul, Scheme.Analytification.evalNorm_res hWUj _ hpW,
    hcoc i j W hWi inf_le_right u p hpW hu]; ring

/-- Glues an `ArchContinuousMetric` from a Zariski open cover of nonvanishing local sections,
positive continuous weights, and the transition cocycle identity. -/
noncomputable def ofLocalBasis : ArchContinuousMetric K M where
  norm U s p := by
    classical exact if _ : p.toScheme ∈ U then
      let i := (hcov p.toScheme).choose
      p.evalNorm (U ⊓ V i) (localCoord M (g i) (hgen i) s) * ν i p else 0
  norm_nonneg U s p := by
    classical by_cases hp : p.toScheme ∈ U
    · simp only [hp, ↓reduceDIte]
      exact mul_nonneg (p.evalNorm_nonneg _ _) (hpos _ p (hcov p.toScheme).choose_spec).le
    · simp [hp]
  norm_of_notMem _ _ _ hp := by classical simp [hp]
  norm_res {U U'} h s p hp := by
    classical simp only [hp, h hp, ↓reduceDIte]; set i := (hcov p.toScheme).choose
    have hW : U' ⊓ V i ≤ U ⊓ V i := inf_le_inf_right _ h
    have hcoord : localCoord M (g i) (hgen i) (M.obj.presheaf.map (homOfLE h).op s) =
        Y.presheaf.map (homOfLE hW).op (localCoord M (g i) (hgen i) s) := by
      apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res M (inf_le_right : U' ⊓ V i ≤ V i) (hgen i)); dsimp only
      have hR := congrArg (M.obj.presheaf.map (homOfLE hW).op) (localCoord_spec M (g i) (hgen i) s)
      simp only [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← op_comp] at hR
      rw [localCoord_spec, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact hR.symm
    rw [hcoord, Scheme.Analytification.evalNorm_res hW _ ⟨hp, (hcov p.toScheme).choose_spec⟩]
  norm_smul U r s p := by
    classical by_cases hp : p.toScheme ∈ U
    · simp only [hp, ↓reduceDIte]; set i := (hcov p.toScheme).choose
      have hcoord : localCoord M (g i) (hgen i) (r • s) =
          Y.presheaf.map (homOfLE inf_le_left : U ⊓ V i ⟶ U).op r *
            localCoord M (g i) (hgen i) s := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res M (inf_le_right : U ⊓ V i ≤ V i) (hgen i)); dsimp only
        rw [localCoord_spec, Scheme.Modules.map_smul, mul_smul, localCoord_spec]
      rw [hcoord, Scheme.Analytification.evalNorm_mul,
        Scheme.Analytification.evalNorm_res inf_le_left r ⟨hp, (hcov p.toScheme).choose_spec⟩,
        mul_assoc]
    · simp [hp]
  norm_pos_of_mem_nonvanishingLocus U s p hp := by
    classical have hpU : p.toScheme ∈ U := M.obj.nonvanishingLocus_le s hp
    simp only [hpU, ↓reduceDIte]; set i := (hcov p.toScheme).choose
    have hpr : p.toScheme ∈ Y.basicOpen (localCoord M (g i) (hgen i) s) := by
      have hm : p.toScheme ∈ M.obj.nonvanishingLocus
          (M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V i ⟶ U).op s) := by
        rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨⟨hpU, (hcov p.toScheme).choose_spec⟩, hp⟩
      rw [← localCoord_spec M (g i) (hgen i) s, Scheme.Modules.nonvanishingLocus_smul] at hm
      exact hm.1
    exact mul_pos (Scheme.Analytification.evalNorm_pos_of_mem_basicOpen _ hpr)
      (hpos i p (hcov p.toScheme).choose_spec)
  continuousOn_norm U s := by
    classical intro p hpU; obtain ⟨i, hpi⟩ := hcov p.toScheme
    have hWopen : IsOpen {q : Y.Analytification K | q.toScheme ∈ U ⊓ V i} :=
      Scheme.Analytification.continuous_toScheme.isOpen_preimage (U ⊓ V i).1 (U ⊓ V i).2
    have hcont' : ContinuousOn
        (fun q : Y.Analytification K ↦ q.evalNorm (U ⊓ V i) (localCoord M (g i) (hgen i) s) *
          ν i q) {q | q.toScheme ∈ U ⊓ V i} :=
      ((Scheme.Analytification.continuousOn_evalNorm (U ⊓ V i) _).mul
        ((hcont i).mono fun _ hq ↦ hq.2))
    refine ((hcont'.continuousAt (hWopen.mem_nhds ⟨hpU, hpi⟩)).congr ?_).continuousWithinAt
    filter_upwards [hWopen.mem_nhds ⟨hpU, hpi⟩] with q hq
    split_ifs with hqU
    · exact ofLocalBasis_indep M V g hgen ν hcoc s hq.1 hq.2 (hcov q.toScheme).choose_spec
    · exact absurd hq.1 hqU

/-- Evaluating an `ofLocalBasis` metric on its `i`-th frame section `g i` recovers `ν i`. -/
theorem ofLocalBasis_norm_apply (i : ι) {p : Y.Analytification K} (hpi : p.toScheme ∈ V i) :
    (ofLocalBasis M V hcov g hgen ν hpos hcont hcoc).norm (V i) (g i) p = ν i p := by
  classical change (if _ : p.toScheme ∈ V i then _ else 0) = _; split_ifs
  rw [ofLocalBasis_indep M V g hgen ν hcoc (g i) hpi (hcov p.toScheme).choose_spec hpi]
  have h1 : localCoord M (g i) (hgen i) (g i) = 1 := by
    apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
      (le_nonvanishingLocus_res M (inf_le_right : V i ⊓ V i ≤ V i) (hgen i)); dsimp only
    rw [localCoord_spec, one_smul]
  rw [h1, Scheme.Analytification.evalNorm_one (show p.toScheme ∈ V i ⊓ V i from ⟨hpi, hpi⟩),
    one_mul]

end OfLocalBasis

end ArchContinuousMetric

end AlgebraicGeometry
