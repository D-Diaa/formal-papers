module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BerkovichAnalytification
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-!
# Canonical Continuous Metrics on Invertible Sheaves over Berkovich Spaces

Canonical Layer 3 theory of continuous metrics on invertible sheaves `L : InvertibleSheaf X`
over the Berkovich analytification `X^{\mathrm{an}}` of a `K`-scheme `X`, built directly on
`BerkovichAnalytification`, `InvertibleSheaf`, `ContinuousMap`, and `InvertibleSheaf.npow`.

## Main declarations

- `AlgebraicGeometry.ContinuousMetric`: continuous metric on an invertible sheaf `L`.
- `AlgebraicGeometry.ContinuousMetric.trivialMetric`: canonical trivial metric on `𝒪_X`.
- `AlgebraicGeometry.ContinuousMetric.twist`: twisting a metric by `φ ∈ C(X^{\mathrm{an}}, ℝ)`.
- `AlgebraicGeometry.ContinuousMetric.relPotential`: relative potential `log (‖·‖₁ / ‖·‖₂)`.
- `AlgebraicGeometry.ContinuousMetric.instLattice`: pointwise lattice order on continuous metrics.
- `AlgebraicGeometry.ContinuousMetric.metricDist`: uniform distance on `ContinuousMetric K L`.
- `AlgebraicGeometry.ContinuousMetric.smallSections`, `truncateBySection`: small global sections
  and section truncation.
- `AlgebraicGeometry.ContinuousMetric.ofIso`, `tensorProduct`, `pow`, `pullback`: functorial
  operations on continuous metrics (`pow` uses canonical `InvertibleSheaf.npow`).
- `AlgebraicGeometry.ContinuousMetric.instNontrivialTrivialSpec`: proved in Lean with standard
  axioms, nontriviality witness.
-/

public section

universe u
open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### Part 4: Canonical Continuous Metrics on Invertible Sheaves -/

section ContinuousMetricSection

open TauCeti.AlgebraicGeometry

/-- A continuous metric on an invertible sheaf `L : InvertibleSheaf X` over a `K`-scheme `X`. -/
structure ContinuousMetric (K : Type u) [NormedField K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] (L : InvertibleSheaf X) where
  /-- Pointwise norm `‖s‖(p)` of a local section `s ∈ Γ(L, U)`, totalized to `0` off `U`. -/
  norm : ∀ (U : X.Opens), Γ(L.obj, U) → X.BerkovichAnalytification K → ℝ
  /-- Section norms are everywhere nonnegative. -/
  norm_nonneg : ∀ U s p, 0 ≤ norm U s p
  /-- Section norms vanish outside the domain `U`. -/
  norm_of_notMem : ∀ U s p, p.point ∉ U → norm U s p = 0
  /-- Compatibility with restriction to smaller opens. -/
  norm_res : ∀ {U V : X.Opens} (h : V ≤ U) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K), p.point ∈ V →
      norm V (L.obj.presheaf.map (homOfLE h).op s) p = norm U s p
  /-- `|·|`-homogeneity under multiplication by regular functions. -/
  norm_smul : ∀ (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K), norm U (r • s) p = X.evalNorm K U r p * norm U s p
  /-- Strict positivity on the nonvanishing locus of a local section. -/
  norm_pos_of_mem_nonvanishingLocus : ∀ (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K), p.point ∈ L.obj.nonvanishingLocus s → 0 < norm U s p
  /-- Continuity of `p ↦ ‖s‖(p)` on `{p | p.point ∈ U}`. -/
  continuousOn_norm : ∀ (U : X.Opens) (s : Γ(L.obj, U)),
    ContinuousOn (norm U s) {p | p.point ∈ U}

namespace ContinuousMetric

/-- The canonical trivial continuous metric on `InvertibleSheaf.trivial X`. -/
@[expose] noncomputable def trivialMetric (K : Type u) [NormedField K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : ContinuousMetric K (InvertibleSheaf.trivial X) where
  norm U s p :=
    X.evalNorm K U (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) p
  norm_nonneg U _ p := X.evalNorm_nonneg U _ p
  norm_of_notMem _ _ _ hp := X.evalNorm_of_notMem _ hp
  norm_res {U V} h s p hp := by
    have hnat : (show Γ(X, V) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app V
        ((InvertibleSheaf.trivial X).obj.presheaf.map (homOfLE h).op s)) =
        X.presheaf.map (homOfLE h).op
          (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) :=
      (InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.naturality_apply (homOfLE h).op s
    rw [hnat, X.evalNorm_res h _ hp]
  norm_smul U r s p := by
    have hsm : (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (r • s)) =
        r * (show Γ(X, U) from (InvertibleSheaf.trivialObjIsoUnit X).hom.app U s) := by
      rw [Scheme.Modules.Hom.app_smul]; rfl
    rw [hsm, X.evalNorm_mul]
  norm_pos_of_mem_nonvanishingLocus U s p hp := by
    refine X.evalNorm_pos_of_mem_basicOpen _ ?_
    rw [← Scheme.Modules.nonvanishingLocus_unit]
    change p.point ∈ (𝟙_ X.Modules).nonvanishingLocus
      ((InvertibleSheaf.trivialObjIsoUnit X).hom.app U s)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X) s]
  continuousOn_norm U _ := X.continuousOn_evalNorm U _

section BasicAPI

variable {K : Type u} [NormedField K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
  {L L₁ L₂ : InvertibleSheaf X}

private theorem exists_trivialization_nv (M : InvertibleSheaf X) (x : X) :
    ∃ (V : X.Opens) (s : Γ(M.obj, V)), x ∈ V ∧ V ≤ M.obj.nonvanishingLocus s := by
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  exact ⟨V, Scheme.Modules.trivializationGenerator M.obj t, hxV,
    by rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]⟩

private theorem vanishing_coord_zero {M : InvertibleSheaf X} {U : X.Opens} {s : Γ(M.obj, U)}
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

/-- Extensionality for continuous metrics: two metrics with identical pointwise norms are equal. -/
@[ext] theorem ext {m₁ m₂ : ContinuousMetric K L} (h : ∀ U s p, m₁.norm U s p = m₂.norm U s p) :
    m₁ = m₂ := by rcases m₁ with ⟨_, _⟩; rcases m₂ with ⟨_, _⟩; congr; funext U s p; exact h U s p

/-- The zero section on any open set has norm `0` everywhere. -/
@[simp, grind =] theorem norm_zero (m : ContinuousMetric K L) (U : X.Opens)
    (p : X.BerkovichAnalytification K) : m.norm U 0 p = 0 := by
  rw [← zero_smul Γ(X, U) (0 : Γ(L.obj, U)), m.norm_smul, X.evalNorm_zero, zero_mul]

/-- A local section has norm `0` at every point outside its nonvanishing locus. -/
theorem norm_eq_zero_of_notMem_nonvanishingLocus (m : ContinuousMetric K L) {U : X.Opens}
    {s : Γ(L.obj, U)} {p : X.BerkovichAnalytification K}
    (hp : p.point ∉ L.obj.nonvanishingLocus s) : m.norm U s p = 0 := by
  by_cases hpU : p.point ∈ U
  · obtain ⟨V, r, g, hpV, hnr, hres⟩ := vanishing_coord_zero hp
    rw [← m.norm_res inf_le_left s p ⟨hpU, hpV⟩, hres, m.norm_smul,
      X.evalNorm_eq_zero_of_notMem_basicOpen r hnr, zero_mul]
  · exact m.norm_of_notMem U s p hpU

/-- A local section has positive norm at `p` iff `p.point` lies in its nonvanishing locus. -/
theorem norm_pos_iff (m : ContinuousMetric K L) {U : X.Opens} {s : Γ(L.obj, U)}
    {p : X.BerkovichAnalytification K} :
    0 < m.norm U s p ↔ p.point ∈ L.obj.nonvanishingLocus s :=
  ⟨fun hpos ↦ by by_contra hp; exact hpos.ne' (m.norm_eq_zero_of_notMem_nonvanishingLocus hp),
    m.norm_pos_of_mem_nonvanishingLocus U s p⟩

private theorem norm_ratio_eq (m₁ m₂ : ContinuousMetric K L) {U₁ U₂ : X.Opens}
    {s₁ : Γ(L.obj, U₁)} {s₂ : Γ(L.obj, U₂)} {p : X.BerkovichAnalytification K}
    (h₁ : p.point ∈ L.obj.nonvanishingLocus s₁) (h₂ : p.point ∈ L.obj.nonvanishingLocus s₂) :
    m₁.norm U₁ s₁ p / m₂.norm U₁ s₁ p = m₁.norm U₂ s₂ p / m₂.norm U₂ s₂ p := by
  let W : X.Opens := L.obj.nonvanishingLocus s₁ ⊓ L.obj.nonvanishingLocus s₂
  have hW₁ : W ≤ U₁ := inf_le_left.trans (L.obj.nonvanishingLocus_le s₁)
  have hW₂ : W ≤ U₂ := inf_le_right.trans (L.obj.nonvanishingLocus_le s₂)
  obtain ⟨r, hr⟩ := ((Scheme.Modules.le_nonvanishingLocus_iff s₁ (homOfLE hW₁)).mp
    inf_le_left W (𝟙 W)).2 (L.obj.presheaf.map (homOfLE hW₂).op s₂)
  have hfac (m : ContinuousMetric K L) : m.norm U₂ s₂ p = X.evalNorm K W r p * m.norm U₁ s₁ p := by
    rw [← m.norm_res hW₂ s₂ p ⟨h₁, h₂⟩, ← hr, Category.id_comp, m.norm_smul,
      m.norm_res hW₁ s₁ p ⟨h₁, h₂⟩]
  have hrne : X.evalNorm K W r p ≠ 0 := fun h0 ↦ by
    have hpos := m₁.norm_pos_of_mem_nonvanishingLocus U₂ s₂ p h₂
    rw [hfac m₁, h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  rw [hfac m₁, hfac m₂, mul_div_mul_left _ _ hrne]

/-- Transport of a continuous metric along an isomorphism `e : L₁ ≅ L₂` of invertible sheaves. -/
@[expose] noncomputable def ofIso (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁) :
    ContinuousMetric K L₂ where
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
    change p.point ∈ L₁.obj.nonvanishingLocus (e'.hom.app U s)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app e' s]
  continuousOn_norm U _ := m.continuousOn_norm U _

/-- Norm formula for the transport `m.ofIso e` along an isomorphism `e : L₁ ≅ L₂`. -/
@[simp, grind =] theorem ofIso_norm (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁) (U : X.Opens)
    (s : Γ(L₂.obj, U)) (p : X.BerkovichAnalytification K) :
    (m.ofIso e).norm U s p = m.norm U (e.inv.hom.app U s) p := rfl

/-- Potential twist `m.twist φ` scaling section norms by `Real.exp (- φ p)`. -/
@[expose] noncomputable def twist (m : ContinuousMetric K L)
    (φ : C(X.BerkovichAnalytification K, ℝ)) : ContinuousMetric K L where
  norm U s p := Real.exp (-φ p) * m.norm U s p
  norm_nonneg U s p := mul_nonneg (Real.exp_nonneg _) (m.norm_nonneg U s p)
  norm_of_notMem U s p hp := by rw [m.norm_of_notMem U s p hp, mul_zero]
  norm_res h s p hp := by rw [m.norm_res h s p hp]
  norm_smul U r s p := by rw [m.norm_smul]; ring
  norm_pos_of_mem_nonvanishingLocus U s p hp :=
    mul_pos (Real.exp_pos _) (m.norm_pos_of_mem_nonvanishingLocus U s p hp)
  continuousOn_norm U s :=
    (Real.continuous_exp.comp φ.continuous.neg).continuousOn.mul (m.continuousOn_norm U s)

/-- Norm formula for the potential twist `m.twist φ`. -/
@[simp, grind =] theorem twist_norm (m : ContinuousMetric K L)
    (φ : C(X.BerkovichAnalytification K, ℝ)) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K) :
    (m.twist φ).norm U s p = Real.exp (-φ p) * m.norm U s p := rfl

/-- Twisting a continuous metric by the zero potential leaves it unchanged. -/
@[simp, grind =] theorem twist_zero (m : ContinuousMetric K L) : m.twist 0 = m := by ext; simp

/-- Consecutive potential twists add their potentials. -/
@[simp, grind =] theorem twist_twist (m : ContinuousMetric K L)
    (φ ψ : C(X.BerkovichAnalytification K, ℝ)) : (m.twist φ).twist ψ = m.twist (φ + ψ) := by
  ext U s p
  simp only [twist_norm, ContinuousMap.add_apply, ← mul_assoc, ← Real.exp_add]; congr 2; ring

private noncomputable def relPotentialFun (m₁ m₂ : ContinuousMetric K L)
    (p : X.BerkovichAnalytification K) : ℝ :=
  let h := exists_trivialization_nv L p.point
  Real.log (m₁.norm h.choose h.choose_spec.choose p / m₂.norm h.choose h.choose_spec.choose p)

private theorem relPotentialFun_eq (m₁ m₂ : ContinuousMetric K L) {U : X.Opens} {s : Γ(L.obj, U)}
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ L.obj.nonvanishingLocus s) :
    relPotentialFun m₁ m₂ p = Real.log (m₁.norm U s p / m₂.norm U s p) := by
  dsimp only [relPotentialFun]; set h := exists_trivialization_nv L p.point
  rw [norm_ratio_eq m₁ m₂ (h.choose_spec.choose_spec.2 h.choose_spec.choose_spec.1) hp]

/-- Relative continuous potential `log(m₁ / m₂) ∈ C(X^{\mathrm{an}}, ℝ)`. -/
noncomputable def relPotential (m₁ m₂ : ContinuousMetric K L) :
    C(X.BerkovichAnalytification K, ℝ) where
  toFun := relPotentialFun m₁ m₂
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro p
    obtain ⟨V, s₀, hpV, hs₀⟩ := exists_trivialization_nv L p.point
    have hWopen := Scheme.BerkovichAnalytification.isOpen_preimage_point (K := K) V
    have hcont : ContinuousOn (fun q ↦ Real.log (m₁.norm V s₀ q / m₂.norm V s₀ q))
        {q | q.point ∈ V} :=
      Real.continuousOn_log.comp
        ((m₁.continuousOn_norm V s₀).div (m₂.continuousOn_norm V s₀) fun q hq ↦
          (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq)).ne')
        fun q hq ↦ (div_pos (m₁.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq))
          (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ q (hs₀ hq))).ne'
    refine (hcont.continuousAt (hWopen.mem_nhds hpV)).congr ?_
    filter_upwards [hWopen.mem_nhds hpV] with q hq using (relPotentialFun_eq m₁ m₂ (hs₀ hq)).symm

/-- On the nonvanishing locus of `s`, `m₁.relPotential m₂ p = Real.log (‖s‖₁(p) / ‖s‖₂(p))`. -/
theorem relPotential_apply_of_mem_nonvanishingLocus (m₁ m₂ : ContinuousMetric K L) {U : X.Opens}
    {s : Γ(L.obj, U)} {p : X.BerkovichAnalytification K}
    (hp : p.point ∈ L.obj.nonvanishingLocus s) :
    m₁.relPotential m₂ p = Real.log (m₁.norm U s p / m₂.norm U s p) := relPotentialFun_eq m₁ m₂ hp

/-- Twisting `m₁` by `m₁.relPotential m₂` recovers `m₂`. -/
@[simp, grind =] theorem twist_relPotential (m₁ m₂ : ContinuousMetric K L) :
    m₁.twist (m₁.relPotential m₂) = m₂ := by
  ext U s p
  by_cases hp : p.point ∈ L.obj.nonvanishingLocus s
  · have h₁ := m₁.norm_pos_of_mem_nonvanishingLocus U s p hp
    have h₂ := m₂.norm_pos_of_mem_nonvanishingLocus U s p hp
    rw [twist_norm, relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ hp,
      Real.exp_neg, Real.exp_log (div_pos h₁ h₂), inv_div, div_mul_cancel₀ _ h₁.ne']
  · rw [twist_norm, m₁.norm_eq_zero_of_notMem_nonvanishingLocus hp,
      m₂.norm_eq_zero_of_notMem_nonvanishingLocus hp, mul_zero]

/-- The relative potential between `m` and `m.twist φ` equals `φ`. -/
@[simp, grind =] theorem relPotential_twist (m : ContinuousMetric K L)
    (φ : C(X.BerkovichAnalytification K, ℝ)) : m.relPotential (m.twist φ) = φ := by
  ext p; obtain ⟨V, s₀, hpV, hs₀⟩ := exists_trivialization_nv L p.point
  have hpos := m.norm_pos_of_mem_nonvanishingLocus V s₀ p (hs₀ hpV)
  rw [relPotential_apply_of_mem_nonvanishingLocus m (m.twist φ) (hs₀ hpV), twist_norm,
    mul_comm, ← div_div, div_self hpos.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- The relative potential of a continuous metric with itself is zero. -/
@[simp, grind =] theorem relPotential_self (m : ContinuousMetric K L) : m.relPotential m = 0 := by
  simpa only [twist_zero] using relPotential_twist m 0

/-- Cocycle identity for relative potentials of continuous metrics. -/
theorem relPotential_add_relPotential (m₁ m₂ m₃ : ContinuousMetric K L) :
    m₁.relPotential m₂ + m₂.relPotential m₃ = m₁.relPotential m₃ := by
  have h : m₁.twist (m₁.relPotential m₂ + m₂.relPotential m₃) = m₃ := by
    rw [← twist_twist, twist_relPotential, twist_relPotential]
  have h' := congrArg m₁.relPotential h; rwa [relPotential_twist] at h'

/-- Swapping the arguments of `relPotential` negates the relative potential. -/
theorem relPotential_symm (m₁ m₂ : ContinuousMetric K L) :
    m₂.relPotential m₁ = -m₁.relPotential m₂ :=
  eq_neg_of_add_eq_zero_left ((relPotential_add_relPotential m₂ m₁ m₂).trans (relPotential_self m₂))

/-- Two continuous metrics have zero relative potential iff they are equal. -/
theorem relPotential_eq_zero_iff (m₁ m₂ : ContinuousMetric K L) :
    m₁.relPotential m₂ = 0 ↔ m₁ = m₂ :=
  ⟨fun h ↦ by rw [← twist_relPotential m₁ m₂, h, twist_zero], fun h ↦ h ▸ relPotential_self m₁⟩

/-! #### Order, Lattice, Uniform Distance, Small Sections, and Truncation -/

/-- Pointwise order on continuous metrics: `m₁ ≤ m₂ ↔ ∀ p, 0 ≤ m₁.relPotential m₂ p`. -/
instance instPartialOrder : PartialOrder (ContinuousMetric K L) where
  le m₁ m₂ := ∀ p, 0 ≤ m₁.relPotential m₂ p
  le_refl _ _ := by simp
  le_trans m₁ m₂ m₃ h₁₂ h₂₃ p := by
    have h := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_add_relPotential m₁ m₂ m₃)
    simp only [ContinuousMap.add_apply] at h; linarith [h₁₂ p, h₂₃ p]
  le_antisymm m₁ m₂ h₁₂ h₂₁ := (relPotential_eq_zero_iff m₁ m₂).mp <| by
    ext p; have h := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_symm m₁ m₂)
    simp only [ContinuousMap.neg_apply] at h; rw [ContinuousMap.zero_apply]; linarith [h₁₂ p, h₂₁ p]

/-- Characterization of `m₁ ≤ m₂` as everywhere nonnegativity of `m₁.relPotential m₂`. -/
theorem le_iff_relPotential_nonneg {m₁ m₂ : ContinuousMetric K L} :
    m₁ ≤ m₂ ↔ ∀ p, 0 ≤ m₁.relPotential m₂ p := Iff.rfl

/-- Characterization of `m₁ ≤ m₂` as the reversed pointwise inequality `‖·‖₂ ≤ ‖·‖₁`. -/
theorem le_iff_norm_le {m₁ m₂ : ContinuousMetric K L} :
    m₁ ≤ m₂ ↔ ∀ U s p, m₂.norm U s p ≤ m₁.norm U s p := by
  refine ⟨fun h U s p ↦ ?_, fun h p ↦ ?_⟩
  · rw [← twist_relPotential m₁ m₂, twist_norm]
    exact mul_le_of_le_one_left (m₁.norm_nonneg U s p)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h p)))
  · obtain ⟨V, s₀, hpV, hs₀⟩ := exists_trivialization_nv L p.point
    rw [relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ (hs₀ hpV)]
    exact Real.log_nonneg ((one_le_div (m₂.norm_pos_of_mem_nonvanishingLocus V s₀ p (hs₀ hpV))).mpr
      (h V s₀ p))

/-- Lattice structure on `ContinuousMetric K L` (`sup` = min of norms, `inf` = max of norms). -/
noncomputable instance instLattice : Lattice (ContinuousMetric K L) where
  sup m₁ m₂ :=
    { norm := fun U s p ↦ min (m₁.norm U s p) (m₂.norm U s p)
      norm_nonneg := fun U s p ↦ le_min (m₁.norm_nonneg U s p) (m₂.norm_nonneg U s p)
      norm_of_notMem := fun U s p hp ↦ by
        rw [m₁.norm_of_notMem U s p hp, m₂.norm_of_notMem U s p hp, min_self]
      norm_res := fun h s p hp ↦ by rw [m₁.norm_res h s p hp, m₂.norm_res h s p hp]
      norm_smul := fun U r s p ↦ by
        rw [m₁.norm_smul, m₂.norm_smul, ← mul_min_of_nonneg _ _ (X.evalNorm_nonneg U r p)]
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
        rw [m₁.norm_smul, m₂.norm_smul, ← mul_max_of_nonneg _ _ (X.evalNorm_nonneg U r p)]
      norm_pos_of_mem_nonvanishingLocus := fun U s p hp ↦
        lt_max_of_lt_left (m₁.norm_pos_of_mem_nonvanishingLocus U s p hp)
      continuousOn_norm := fun U s ↦ (m₁.continuousOn_norm U s).sup (m₂.continuousOn_norm U s) }
  inf_le_left _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ le_max_left _ _
  inf_le_right _ _ := le_iff_norm_le.mpr fun _ _ _ ↦ le_max_right _ _
  le_inf _ _ _ h₁ h₂ := le_iff_norm_le.mpr fun U s p ↦
    max_le (le_iff_norm_le.mp h₁ U s p) (le_iff_norm_le.mp h₂ U s p)

/-- The supremum `m₁ ⊔ m₂` has pointwise norm `min (m₁.norm U s p) (m₂.norm U s p)`. -/
@[simp, grind =] theorem sup_norm (m₁ m₂ : ContinuousMetric K L) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K) :
    (m₁ ⊔ m₂).norm U s p = min (m₁.norm U s p) (m₂.norm U s p) := rfl

/-- The infimum `m₁ ⊓ m₂` has pointwise norm `max (m₁.norm U s p) (m₂.norm U s p)`. -/
@[simp, grind =] theorem inf_norm (m₁ m₂ : ContinuousMetric K L) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K) :
    (m₁ ⊓ m₂).norm U s p = max (m₁.norm U s p) (m₂.norm U s p) := rfl

/-- Uniform distance `⨆ p, |m₁.relPotential m₂ p|` between continuous metrics on `L`. -/
@[expose] noncomputable def metricDist (m₁ m₂ : ContinuousMetric K L) : ℝ :=
  ⨆ p : X.BerkovichAnalytification K, |m₁.relPotential m₂ p|

/-- Unfolding lemma for the uniform distance `m₁.metricDist m₂`. -/
theorem metricDist_def (m₁ m₂ : ContinuousMetric K L) :
    m₁.metricDist m₂ = ⨆ p : X.BerkovichAnalytification K, |m₁.relPotential m₂ p| := rfl

/-- The uniform distance between any two continuous metrics is nonnegative. -/
theorem metricDist_nonneg (m₁ m₂ : ContinuousMetric K L) : 0 ≤ m₁.metricDist m₂ :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The uniform distance from a continuous metric to itself is `0`. -/
@[simp, grind =] theorem metricDist_self (m : ContinuousMetric K L) : m.metricDist m = 0 := by
  simp [metricDist_def]

/-- Symmetry of the uniform distance `metricDist`. -/
theorem metricDist_symm (m₁ m₂ : ContinuousMetric K L) : m₁.metricDist m₂ = m₂.metricDist m₁ := by
  simp only [metricDist_def, relPotential_symm m₂ m₁, ContinuousMap.neg_apply, abs_neg]

/-- On compact `X^{\mathrm{an}}`, `|m₁.relPotential m₂ p|` is bounded by `m₁.metricDist m₂`. -/
theorem abs_relPotential_le_metricDist [CompactSpace (X.BerkovichAnalytification K)]
    (m₁ m₂ : ContinuousMetric K L) (p : X.BerkovichAnalytification K) :
    |m₁.relPotential m₂ p| ≤ m₁.metricDist m₂ :=
  le_ciSup (by simpa only [Set.image_univ] using
    isCompact_univ.bddAbove_image (m₁.relPotential m₂).continuous.abs.continuousOn) p

/-- Triangle inequality for the uniform metric distance `metricDist` when `X^{\mathrm{an}}` is
compact. -/
theorem metricDist_triangle [CompactSpace (X.BerkovichAnalytification K)]
    (m₁ m₂ m₃ : ContinuousMetric K L) :
    m₁.metricDist m₃ ≤ m₁.metricDist m₂ + m₂.metricDist m₃ := by
  refine Real.iSup_le (fun p ↦ ?_) (add_nonneg (metricDist_nonneg _ _) (metricDist_nonneg _ _))
  have hcoc := congrArg (fun f : C(_, ℝ) ↦ f p) (relPotential_add_relPotential m₁ m₂ m₃)
  simp only [ContinuousMap.add_apply] at hcoc
  exact hcoc ▸ (abs_add_le _ _).trans
    (add_le_add (abs_relPotential_le_metricDist m₁ m₂ p) (abs_relPotential_le_metricDist m₂ m₃ p))

/-- Global sections of `L` with supremum norm `≤ 1` for a continuous metric `m`. -/
@[expose] def smallSections (m : ContinuousMetric K L) : Set Γ(L.obj, ⊤) :=
  {s | ∀ p : X.BerkovichAnalytification K, m.norm ⊤ s p ≤ 1}

/-- Membership characterization for `m.smallSections`. -/
@[simp, grind =] theorem mem_smallSections_iff (m : ContinuousMetric K L) (s : Γ(L.obj, ⊤)) :
    s ∈ m.smallSections ↔ ∀ p : X.BerkovichAnalytification K, m.norm ⊤ s p ≤ 1 := Iff.rfl

/-- Larger metrics in the potential order have more small global sections. -/
theorem smallSections_mono {m₁ m₂ : ContinuousMetric K L} (h : m₁ ≤ m₂) :
    m₁.smallSections ⊆ m₂.smallSections := fun s hs p ↦ (le_iff_norm_le.mp h ⊤ s p).trans (hs p)

/-- Truncation of `m` by a global section `s₀`, scaling norms by `(max 1 (m.norm ⊤ s₀ p))⁻¹`. -/
@[expose] noncomputable def truncateBySection (m : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    ContinuousMetric K L :=
  m.twist ⟨fun p ↦ Real.log (max 1 (m.norm ⊤ s₀ p)),
    Real.continuousOn_log.comp_continuous
      (continuous_const.max (continuousOn_univ.mp (m.continuousOn_norm ⊤ s₀)))
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'⟩

/-- Norm formula for the section-truncated metric `m.truncateBySection s₀`. -/
@[simp, grind =] theorem truncateBySection_norm (m : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤))
    (U : X.Opens) (s : Γ(L.obj, U)) (p : X.BerkovichAnalytification K) :
    (m.truncateBySection s₀).norm U s p = (max 1 (m.norm ⊤ s₀ p))⁻¹ * m.norm U s p := by
  rw [truncateBySection, twist_norm, ContinuousMap.coe_mk, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans_le (le_max_left 1 _))]

/-- Section truncation increases a metric in the pointwise potential order. -/
theorem le_truncateBySection (m : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    m ≤ m.truncateBySection s₀ := fun p ↦ by
  rw [truncateBySection, relPotential_twist]; exact Real.log_nonneg (le_max_left 1 _)

/-- If `m₁ ≤ m` and `s₀` is a small section of `m`, then `m₁.truncateBySection s₀ ≤ m`. -/
theorem truncateBySection_le {m₁ m : ContinuousMetric K L} (h : m₁ ≤ m) {s₀ : Γ(L.obj, ⊤)}
    (hs₀ : s₀ ∈ m.smallSections) : m₁.truncateBySection s₀ ≤ m := by
  refine le_iff_norm_le.mpr fun U s p ↦ ?_
  have hmax_pos : 0 < max 1 (m₁.norm ⊤ s₀ p) := zero_lt_one.trans_le (le_max_left 1 _)
  rw [truncateBySection_norm, inv_mul_eq_div, le_div_iff₀' hmax_pos]
  rcases max_cases 1 (m₁.norm ⊤ s₀ p) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq, one_mul]; exact le_iff_norm_le.mp h U s p
  · rw [heq]
    have hrel := congrArg (fun m' : ContinuousMetric K L ↦ m'.norm U s p) (twist_relPotential m₁ m)
    have hrel₀ := congrArg (fun m' : ContinuousMetric K L ↦ m'.norm ⊤ s₀ p)
      (twist_relPotential m₁ m)
    rw [twist_norm] at hrel hrel₀
    nlinarith [hs₀ p, m₁.norm_nonneg U s p]

/-- Truncating `m` by `s₀` makes `s₀` a small section of the truncated metric. -/
theorem mem_smallSections_truncateBySection (m : ContinuousMetric K L) (s₀ : Γ(L.obj, ⊤)) :
    s₀ ∈ (m.truncateBySection s₀).smallSections := fun p ↦ by
  have hmax_pos : 0 < max 1 (m.norm ⊤ s₀ p) := zero_lt_one.trans_le (le_max_left 1 _)
  rw [truncateBySection_norm, inv_mul_eq_div, div_le_one hmax_pos]
  exact le_max_right 1 _

/-! #### Gluing from Local Nonvanishing Frames, Tensor Products, Powers, and Pullbacks -/

private abbrev LocalFrame {Y : Scheme.{u}} (M : InvertibleSheaf Y) :=
  Σ (V : Y.Opens), {e : Γ(M.obj, V) // V ≤ M.obj.nonvanishingLocus e}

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

variable {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (M : InvertibleSheaf Y) {ι : Type*}
  (V : ι → Y.Opens) (hcov : ∀ y : Y, ∃ i, y ∈ V i) (g : ∀ i, Γ(M.obj, V i))
  (hgen : ∀ i, V i ≤ M.obj.nonvanishingLocus (g i)) (ν : ι → Y.BerkovichAnalytification K → ℝ)
  (hpos : ∀ i p, p.point ∈ V i → 0 < ν i p) (hcont : ∀ i, ContinuousOn (ν i) {p | p.point ∈ V i})
  (hcoc : ∀ i j (W : Y.Opens) (hi : W ≤ V i) (hj : W ≤ V j) (u : Γ(Y, W))
    (p : Y.BerkovichAnalytification K), p.point ∈ W →
    u • M.obj.presheaf.map (homOfLE hi).op (g i) = M.obj.presheaf.map (homOfLE hj).op (g j) →
    ν j p = Y.evalNorm K W u p * ν i p)

include hcoc in
private theorem ofLocalBasis_indep {U : Y.Opens} (s : Γ(M.obj, U))
    {p : Y.BerkovichAnalytification K} (hpU : p.point ∈ U) {i j : ι}
    (hpi : p.point ∈ V i) (hpj : p.point ∈ V j) :
    Y.evalNorm K (U ⊓ V i) (localCoord M (g i) (hgen i) s) p * ν i p =
      Y.evalNorm K (U ⊓ V j) (localCoord M (g j) (hgen j) s) p * ν j p := by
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
  have hpW : p.point ∈ W := ⟨⟨hpU, hpi⟩, hpj⟩
  rw [← Y.evalNorm_res inf_le_left _ hpW, ← hreq, Y.evalNorm_mul, Y.evalNorm_res hWUj _ hpW,
    hcoc i j W hWi inf_le_right u p hpW hu]; ring

private noncomputable def ofLocalBasis : ContinuousMetric K M where
  norm U s p := by
    classical exact if _ : p.point ∈ U then
      let i := (hcov p.point).choose
      Y.evalNorm K (U ⊓ V i) (localCoord M (g i) (hgen i) s) p * ν i p else 0
  norm_nonneg U s p := by
    classical by_cases hp : p.point ∈ U
    · simp only [hp, ↓reduceDIte]
      exact mul_nonneg (Y.evalNorm_nonneg _ _ p) (hpos _ p (hcov p.point).choose_spec).le
    · simp [hp]
  norm_of_notMem _ _ _ hp := by classical simp [hp]
  norm_res {U U'} h s p hp := by
    classical simp only [hp, h hp, ↓reduceDIte]; set i := (hcov p.point).choose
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
    rw [hcoord, Y.evalNorm_res hW _ ⟨hp, (hcov p.point).choose_spec⟩]
  norm_smul U r s p := by
    classical by_cases hp : p.point ∈ U
    · simp only [hp, ↓reduceDIte]; set i := (hcov p.point).choose
      have hcoord : localCoord M (g i) (hgen i) (r • s) =
          Y.presheaf.map (homOfLE inf_le_left : U ⊓ V i ⟶ U).op r *
            localCoord M (g i) (hgen i) s := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res M (inf_le_right : U ⊓ V i ≤ V i) (hgen i)); dsimp only
        rw [localCoord_spec, Scheme.Modules.map_smul, mul_smul, localCoord_spec]
      rw [hcoord, Y.evalNorm_mul, Y.evalNorm_res inf_le_left r ⟨hp, (hcov p.point).choose_spec⟩,
        mul_assoc]
    · simp [hp]
  norm_pos_of_mem_nonvanishingLocus U s p hp := by
    classical have hpU : p.point ∈ U := M.obj.nonvanishingLocus_le s hp
    simp only [hpU, ↓reduceDIte]; set i := (hcov p.point).choose
    have hpr : p.point ∈ Y.basicOpen (localCoord M (g i) (hgen i) s) := by
      have hm : p.point ∈ M.obj.nonvanishingLocus
          (M.obj.presheaf.map (homOfLE inf_le_left : U ⊓ V i ⟶ U).op s) := by
        rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨⟨hpU, (hcov p.point).choose_spec⟩, hp⟩
      rw [← localCoord_spec M (g i) (hgen i) s, Scheme.Modules.nonvanishingLocus_smul] at hm
      exact hm.1
    exact mul_pos (Y.evalNorm_pos_of_mem_basicOpen _ hpr) (hpos i p (hcov p.point).choose_spec)
  continuousOn_norm U s := by
    classical intro p hpU; obtain ⟨i, hpi⟩ := hcov p.point
    have hWopen := Scheme.BerkovichAnalytification.isOpen_preimage_point (K := K) (U ⊓ V i)
    have hcont' : ContinuousOn (fun q ↦ Y.evalNorm K (U ⊓ V i) (localCoord M (g i) (hgen i) s) q *
        ν i q) {q | q.point ∈ U ⊓ V i} :=
      (Y.continuousOn_evalNorm (U ⊓ V i) _).mul ((hcont i).mono fun _ hq ↦ hq.2)
    refine ((hcont'.continuousAt (hWopen.mem_nhds ⟨hpU, hpi⟩)).congr ?_).continuousWithinAt
    filter_upwards [hWopen.mem_nhds ⟨hpU, hpi⟩] with q hq
    split_ifs with hqU
    · exact ofLocalBasis_indep M V g hgen ν hcoc s hq.1 hq.2 (hcov q.point).choose_spec
    · exact absurd hq.1 hqU

private theorem ofLocalBasis_norm_apply (i : ι) {p : Y.BerkovichAnalytification K}
    (hpi : p.point ∈ V i) :
    (ofLocalBasis M V hcov g hgen ν hpos hcont hcoc).norm (V i) (g i) p = ν i p := by
  classical change (if _ : p.point ∈ V i then _ else 0) = _; split_ifs
  rw [ofLocalBasis_indep M V g hgen ν hcoc (g i) hpi (hcov p.point).choose_spec hpi]
  have h1 : localCoord M (g i) (hgen i) (g i) = 1 := by
    apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
      (le_nonvanishingLocus_res M (inf_le_right : V i ⊓ V i ≤ V i) (hgen i)); dsimp only
    rw [localCoord_spec, one_smul]
  rw [h1, Y.evalNorm_one (show p.point ∈ V i ⊓ V i from ⟨hpi, hpi⟩), one_mul]

end OfLocalBasis

private noncomputable def modTensor (M N : X.Modules) : X.Modules :=
  TauCeti.SheafOfModules.tensorProduct X.sheaf M N

private noncomputable def tensorIso (L₁ L₂ : InvertibleSheaf X) :
    (L₁.tensorProduct L₂).obj ≅ modTensor L₁.obj L₂.obj :=
  eqToIso (InvertibleSheaf.tensorProduct_obj L₁ L₂)

private noncomputable def tensorPure (M N : X.Modules) (U : X.Opens) (s₁ : Γ(M, U))
    (s₂ : Γ(N, U)) : Γ(modTensor M N, U) :=
  (TauCeti.SheafOfModules.tensorProductIso X.sheaf M N).inv.val.app (op U)
    (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
      ((M : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).val ⊗
        (N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).val)).app (op U)
      (s₁ ⊗ₜ[(X.sheaf.obj).obj (op U)] s₂))

private noncomputable def modTensorStalkEquiv (M N : X.Modules) (x : X) :
    (modTensor M N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      M.presheaf.stalk x ⊗[X.presheaf.stalk x] N.presheaf.stalk x :=
  TauCeti.SheafOfModules.tensorStalkEquiv X.sheaf M N x

private theorem modTensorStalkEquiv_germ (M N : X.Modules) (U : X.Opens) (x : X) (hx : x ∈ U)
    (s₁ : Γ(M, U)) (s₂ : Γ(N, U)) :
    modTensorStalkEquiv M N x ((modTensor M N).presheaf.germ U x hx (tensorPure M N U s₁ s₂)) =
      M.presheaf.germ U x hx s₁ ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx s₂ :=
  (TauCeti.SheafOfModules.tensorStalkEquiv_apply X.sheaf M N x _).trans
    (TauCeti.SheafOfModules.tensorStalkComparison_germ_unit_tmul X.sheaf M N x U hx s₁ s₂)

/-- The pure tensor section `s₁ ⊗ₜ s₂` in `Γ((L₁.tensorProduct L₂).obj, U)`. -/
noncomputable def tensorSection (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    Γ((L₁.tensorProduct L₂).obj, U) :=
  (tensorIso L₁ L₂).inv.app U (tensorPure L₁.obj L₂.obj U s₁ s₂)

private theorem tensorIso_hom_tensorSection (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    (tensorIso L₁ L₂).hom.app U (tensorSection U s₁ s₂) = tensorPure L₁.obj L₂.obj U s₁ s₂ := by
  change ((tensorIso L₁ L₂).inv.app U ≫ (tensorIso L₁ L₂).hom.app U) _ = _
  rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

private theorem tensorPure_smul_of_eq (U : X.Opens) (r : Γ(X, U)) (s₁ s₁' : Γ(L₁.obj, U))
    (s₂ s₂' : Γ(L₂.obj, U)) (h : s₁' ⊗ₜ[Γ(X, U)] s₂' = r • (s₁ ⊗ₜ[Γ(X, U)] s₂)) :
    tensorSection U s₁' s₂' = r • tensorSection U s₁ s₂ := by
  dsimp only [tensorSection]; rw [← Scheme.Modules.Hom.app_smul]; congr 1
  have h1 := ((TauCeti.SheafOfModules.tensorProductIso X.sheaf L₁.obj L₂.obj).inv.val.app
    (op U)).hom.map_smul r
  have h2 := (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
      ((L₁.obj : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).val ⊗
        (L₂.obj : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).val)).app
    (op U)).hom.map_smul r
  exact (congrArg _ ((congrArg _ h).trans (h2 _))).trans (h1 _)

private theorem mem_nonvanishingLocus_tensorSection {U : X.Opens} {s₁ : Γ(L₁.obj, U)}
    {s₂ : Γ(L₂.obj, U)} {x : X} (h₁ : x ∈ L₁.obj.nonvanishingLocus s₁)
    (h₂ : x ∈ L₂.obj.nonvanishingLocus s₂) :
    x ∈ (L₁.tensorProduct L₂).obj.nonvanishingLocus (tensorSection U s₁ s₂) := by
  have hxU : x ∈ U := L₁.obj.nonvanishingLocus_le s₁ h₁
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (modTensor L₁.obj L₂.obj) :=
    (show (L₁.tensorProduct L₂).obj = modTensor L₁.obj L₂.obj from
      InvertibleSheaf.tensorProduct_obj L₁ L₂) ▸ (L₁.tensorProduct L₂).property
  rw [← Scheme.Modules.nonvanishingLocus_hom_app (tensorIso L₁ L₂) (tensorSection U s₁ s₂),
    tensorIso_hom_tensorSection, Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hxU]
  let e := modTensorStalkEquiv L₁.obj L₂.obj x
  have he := modTensorStalkEquiv_germ L₁.obj L₂.obj U x hxU s₁ s₂
  have hspan : Submodule.span (X.presheaf.stalk x)
      {L₁.obj.presheaf.germ U x hxU s₁ ⊗ₜ[X.presheaf.stalk x] L₂.obj.presheaf.germ U x hxU s₂} =
      ⊤ := eq_top_iff.mpr fun t _ ↦ by
    refine TensorProduct.inductionOn t (fun a b ↦ ?_) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    obtain ⟨r₁, hr₁⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
      ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hxU).mp h₁) a
    obtain ⟨r₂, hr₂⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
      ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hxU).mp h₂) b
    exact Submodule.mem_span_singleton.mpr ⟨r₁ * r₂, by
      rw [← hr₁, ← hr₂, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]⟩
  refine (Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan (e g)
  exact ⟨r, e.injective (by rw [map_smul, he, hr])⟩

private theorem tensorSection_res {U V : X.Opens} (h : V ≤ U) (s₁ : Γ(L₁.obj, U))
    (s₂ : Γ(L₂.obj, U)) :
    (L₁.tensorProduct L₂).obj.presheaf.map (homOfLE h).op (tensorSection U s₁ s₂) =
      tensorSection V (L₁.obj.presheaf.map (homOfLE h).op s₁)
        (L₂.obj.presheaf.map (homOfLE h).op s₂) := by
  have hinj : Function.Injective ((tensorIso L₁ L₂).hom.app V) :=
    Function.LeftInverse.injective (g := (tensorIso L₁ L₂).inv.app V) fun s ↦ by
      change ((tensorIso L₁ L₂).hom.app V ≫ (tensorIso L₁ L₂).inv.app V) s = s
      rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  apply hinj
  have hnat := (tensorIso L₁ L₂).hom.mapPresheaf.naturality_apply (homOfLE h).op
    (tensorSection U s₁ s₂)
  change (tensorIso L₁ L₂).hom.app V _ = (modTensor L₁.obj L₂.obj).presheaf.map (homOfLE h).op
    ((tensorIso L₁ L₂).hom.app U _) at hnat
  rw [hnat, tensorIso_hom_tensorSection, tensorIso_hom_tensorSection]
  refine TopCat.Presheaf.section_ext (⟨(modTensor L₁.obj L₂.obj).presheaf,
    (modTensor L₁.obj L₂.obj).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) V _ _ fun x hx ↦ ?_
  apply (modTensorStalkEquiv L₁.obj L₂.obj x).injective
  change modTensorStalkEquiv L₁.obj L₂.obj x ((modTensor L₁.obj L₂.obj).presheaf.germ V x hx _) =
    modTensorStalkEquiv L₁.obj L₂.obj x ((modTensor L₁.obj L₂.obj).presheaf.germ V x hx _)
  rw [TopCat.Presheaf.germ_res_apply, modTensorStalkEquiv_germ, modTensorStalkEquiv_germ,
    TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]

/-- Tensor product `m₁.tensorProduct m₂` of continuous metrics on `L₁.tensorProduct L₂`. -/
noncomputable def tensorProduct (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    ContinuousMetric K (L₁.tensorProduct L₂) :=
  ofLocalBasis (L₁.tensorProduct L₂) (ι := LocalFrame L₁ × LocalFrame L₂) (fun i ↦ i.1.1 ⊓ i.2.1)
    (fun x ↦ by
      obtain ⟨V₁, e₁, hx₁, h₁⟩ := exists_trivialization_nv L₁ x
      obtain ⟨V₂, e₂, hx₂, h₂⟩ := exists_trivialization_nv L₂ x
      exact ⟨(⟨V₁, e₁, h₁⟩, ⟨V₂, e₂, h₂⟩), hx₁, hx₂⟩)
    (fun i ↦ tensorSection (i.1.1 ⊓ i.2.1) (L₁.obj.presheaf.map (homOfLE inf_le_left).op i.1.2.1)
      (L₂.obj.presheaf.map (homOfLE inf_le_right).op i.2.2.1))
    (fun i _ hx ↦ mem_nonvanishingLocus_tensorSection
      (le_nonvanishingLocus_res L₁ inf_le_left i.1.2.2 hx)
      (le_nonvanishingLocus_res L₂ inf_le_right i.2.2.2 hx))
    (fun i p ↦ m₁.norm i.1.1 i.1.2.1 p * m₂.norm i.2.1 i.2.2.1 p)
    (fun i p hp ↦ mul_pos (m₁.norm_pos_of_mem_nonvanishingLocus _ _ p (i.1.2.2 hp.1))
      (m₂.norm_pos_of_mem_nonvanishingLocus _ _ p (i.2.2.2 hp.2)))
    (fun i ↦ ((m₁.continuousOn_norm i.1.1 i.1.2.1).mono
        (fun _ (hq : _ ∈ {p : X.BerkovichAnalytification K | p.point ∈ i.1.1 ⊓ i.2.1}) ↦ hq.1)).mul
      ((m₂.continuousOn_norm i.2.1 i.2.2.1).mono
        (fun _ (hq : _ ∈ {p : X.BerkovichAnalytification K | p.point ∈ i.1.1 ⊓ i.2.1}) ↦ hq.2)))
    (fun i j W hi hj u p hpW hu ↦ by
      have hi₁ : W ≤ i.1.1 := hi.trans inf_le_left; have hi₂ : W ≤ i.2.1 := hi.trans inf_le_right
      have hj₁ : W ≤ j.1.1 := hj.trans inf_le_left; have hj₂ : W ≤ j.2.1 := hj.trans inf_le_right
      obtain ⟨a₁, ha₁⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L₁ hi₁ i.1.2.2) (L₁.obj.presheaf.map (homOfLE hj₁).op j.1.2.1)
      obtain ⟨a₂, ha₂⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L₂ hi₂ i.2.2.2) (L₂.obj.presheaf.map (homOfLE hj₂).op j.2.2.1)
      dsimp only at ha₁ ha₂
      have hua : a₁ * a₂ = u := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res (L₁.tensorProduct L₂) hi fun _ hx ↦
            mem_nonvanishingLocus_tensorSection (le_nonvanishingLocus_res L₁ inf_le_left i.1.2.2 hx)
              (le_nonvanishingLocus_res L₂ inf_le_right i.2.2.2 hx))
        dsimp only; rw [hu, tensorSection_res, tensorSection_res]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        rw [mul_smul, ← tensorPure_smul_of_eq W a₂ _ _ _ _ (TensorProduct.tmul_smul a₂ _ _),
          ← tensorPure_smul_of_eq W a₁ _ _ _ _ (TensorProduct.smul_tmul' a₁ _ _).symm, ha₁, ha₂]
      rw [← m₁.norm_res hj₁ _ p hpW, ← m₂.norm_res hj₂ _ p hpW, ← ha₁, ← ha₂, m₁.norm_smul,
        m₂.norm_smul, m₁.norm_res hi₁ _ p hpW, m₂.norm_res hi₂ _ p hpW, ← hua, X.evalNorm_mul]
      ring)

/-- On pure tensor sections, `(m₁.tensorProduct m₂).norm` factors as `m₁.norm * m₂.norm`. -/
theorem tensorProduct_norm_tensorSection (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂)
    (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) (p : X.BerkovichAnalytification K) :
    (m₁.tensorProduct m₂).norm U (tensorSection U s₁ s₂) p = m₁.norm U s₁ p * m₂.norm U s₂ p := by
  by_cases hpU : p.point ∈ U
  · by_cases h₁ : p.point ∈ L₁.obj.nonvanishingLocus s₁
    · by_cases h₂ : p.point ∈ L₂.obj.nonvanishingLocus s₂
      · let W₁ := L₁.obj.nonvanishingLocus s₁; let W₂ := L₂.obj.nonvanishingLocus s₂
        let e₁ := L₁.obj.presheaf.map (homOfLE (L₁.obj.nonvanishingLocus_le s₁)).op s₁
        let e₂ := L₂.obj.presheaf.map (homOfLE (L₂.obj.nonvanishingLocus_le s₂)).op s₂
        have he₁ : W₁ ≤ L₁.obj.nonvanishingLocus e₁ := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
        have he₂ : W₂ ≤ L₂.obj.nonvanishingLocus e₂ := by
          rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
        have hW : W₁ ⊓ W₂ ≤ U := inf_le_left.trans (L₁.obj.nonvanishingLocus_le s₁)
        have hres : (L₁.tensorProduct L₂).obj.presheaf.map (homOfLE hW).op
            (tensorSection U s₁ s₂) = tensorSection (W₁ ⊓ W₂)
              (L₁.obj.presheaf.map (homOfLE inf_le_left).op e₁)
              (L₂.obj.presheaf.map (homOfLE inf_le_right).op e₂) := by
          rw [tensorSection_res]
          simp only [e₁, e₂, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
        have h12 : p.point ∈ W₁ ⊓ W₂ := ⟨h₁, h₂⟩
        let idx : LocalFrame L₁ × LocalFrame L₂ := (⟨W₁, e₁, he₁⟩, ⟨W₂, e₂, he₂⟩)
        rw [← (m₁.tensorProduct m₂).norm_res hW _ p h12, hres, tensorProduct,
          ofLocalBasis_norm_apply _ _ _ _ _ _ _ _ _ idx h12,
          m₁.norm_res (L₁.obj.nonvanishingLocus_le s₁) s₁ p h₁,
          m₂.norm_res (L₂.obj.nonvanishingLocus_le s₂) s₂ p h₂]
      · obtain ⟨V, r, g, hpV, hr, hres⟩ := vanishing_coord_zero h₂
        rw [m₂.norm_eq_zero_of_notMem_nonvanishingLocus h₂, mul_zero,
          ← (m₁.tensorProduct m₂).norm_res (inf_le_left : U ⊓ V ≤ U) _ p ⟨hpU, hpV⟩,
          tensorSection_res, hres,
          tensorPure_smul_of_eq _ r _ _ _ _ (TensorProduct.tmul_smul r _ _),
          (m₁.tensorProduct m₂).norm_smul, X.evalNorm_eq_zero_of_notMem_basicOpen r hr, zero_mul]
    · obtain ⟨V, r, g, hpV, hr, hres⟩ := vanishing_coord_zero h₁
      rw [m₁.norm_eq_zero_of_notMem_nonvanishingLocus h₁, zero_mul,
        ← (m₁.tensorProduct m₂).norm_res (inf_le_left : U ⊓ V ≤ U) _ p ⟨hpU, hpV⟩,
        tensorSection_res, hres,
        tensorPure_smul_of_eq _ r _ _ _ _ (TensorProduct.smul_tmul' r _ _).symm,
        (m₁.tensorProduct m₂).norm_smul, X.evalNorm_eq_zero_of_notMem_basicOpen r hr, zero_mul]
  · rw [(m₁.tensorProduct m₂).norm_of_notMem U _ p hpU, m₁.norm_of_notMem U s₁ p hpU, zero_mul]

/-- Transparent identification `(L₁.tensorProduct L₂).obj ≅ L₁.obj ⊗ L₂.obj`. -/
@[expose] noncomputable def tensorObjIso (L₁ L₂ : InvertibleSheaf X) :
    (L₁.tensorProduct L₂).obj ≅ L₁.obj ⊗ L₂.obj :=
  eqToIso (InvertibleSheaf.tensorProduct_obj L₁ L₂) ≪≫
    TauCeti.SheafOfModules.tensorProductIso X.sheaf L₁.obj L₂.obj ≪≫
    (L₁.obj.tensorUnderlyingIso L₂.obj).symm

/-- `tensorSection` agrees with the lax-monoidal product via `(tensorObjIso L₁ L₂).inv`. -/
theorem tensorSection_eq_μ (U : X.Opens) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    tensorSection U s₁ s₂ = (tensorObjIso L₁ L₂).inv.app U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
        (s₁ ⊗ₜ[Γ(X, U)] s₂)) := by
  let M₁ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := L₁.obj
  let M₂ : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) := L₂.obj
  let s₁' : M₁.val.obj (op U) := s₁; let s₂' : M₂.val.obj (op U) := s₂
  let u : M₁.val ⊗ M₂.val ⟶ (_root_.SheafOfModules.forget
      (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)).obj
      ((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).obj
        (M₁.val ⊗ M₂.val)) := (PresheafOfModules.sheafificationAdjunction _).unit.app _
  have hunit : (TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).unit.app
      (M₁.val ⊗ M₂.val) = u := by
    apply ((TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).homEquiv
      (M₁.val ⊗ M₂.val) _).symm.injective
    rw [Adjunction.homEquiv_symm_unit, Adjunction.homEquiv_counit,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf,
      TauCeti.SheafOfModules.sheafificationIso_hom]
    exact ((PresheafOfModules.sheafificationAdjunction _).left_triangle_components _).symm
  have hμ := ConcreteCategory.congr_hom
    (congrArg (fun f : (M₁.val ⊗ M₂.val) ⟶ (M₁ ⊗ M₂).val ↦ f.app (op U))
      ((TauCeti.SheafOfModules.forget_μ X.sheaf M₁ M₂).trans (congrArg (· ≫ _) hunit)))
    (s₁' ⊗ₜ[(X.sheaf.obj).obj (op U)] s₂')
  exact congrArg ((tensorIso L₁ L₂).inv.app U) <|
    congrArg ((TauCeti.SheafOfModules.tensorProductIso X.sheaf L₁.obj L₂.obj).inv.val.app (op U)) <|
      ((congrArg ((M₁.tensorUnderlyingIso M₂).hom.val.app (op U)) hμ).trans <|
        ConcreteCategory.congr_hom
          (congrArg (fun f ↦ f.val.app (op U)) (M₁.tensorUnderlyingIso M₂).inv_hom_id) _).symm

/-- Pure tensor sections of locally nonvanishing sections are locally nonvanishing. -/
theorem mem_nonvanishingLocus_tensorSection_of_mem {U : X.Opens} {s₁ : Γ(L₁.obj, U)}
    {s₂ : Γ(L₂.obj, U)} {x : X} (h₁ : x ∈ L₁.obj.nonvanishingLocus s₁)
    (h₂ : x ∈ L₂.obj.nonvanishingLocus s₂) :
    x ∈ (L₁.tensorProduct L₂).obj.nonvanishingLocus (tensorSection U s₁ s₂) :=
  mem_nonvanishingLocus_tensorSection h₁ h₂

/-- Relative potentials add under `ContinuousMetric.tensorProduct`. -/
theorem relPotential_tensorProduct (m₁ m₁' : ContinuousMetric K L₁)
    (m₂ m₂' : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).relPotential (m₁'.tensorProduct m₂') =
      m₁.relPotential m₁' + m₂.relPotential m₂' := by
  ext p
  obtain ⟨V₁, s₁, hp₁, hs₁⟩ := exists_trivialization_nv L₁ p.point
  obtain ⟨V₂, s₂, hp₂, hs₂⟩ := exists_trivialization_nv L₂ p.point
  have he₁ := le_nonvanishingLocus_res L₁ (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hs₁ ⟨hp₁, hp₂⟩
  have he₂ := le_nonvanishingLocus_res L₂ (inf_le_right : V₁ ⊓ V₂ ≤ V₂) hs₂ ⟨hp₁, hp₂⟩
  rw [relPotential_apply_of_mem_nonvanishingLocus _ _ (mem_nonvanishingLocus_tensorSection he₁ he₂),
    ContinuousMap.add_apply, relPotential_apply_of_mem_nonvanishingLocus _ _ he₁,
    relPotential_apply_of_mem_nonvanishingLocus _ _ he₂, tensorProduct_norm_tensorSection,
    tensorProduct_norm_tensorSection, mul_div_mul_comm, Real.log_mul
      (div_pos (m₁.norm_pos_of_mem_nonvanishingLocus _ _ p he₁)
        (m₁'.norm_pos_of_mem_nonvanishingLocus _ _ p he₁)).ne'
      (div_pos (m₂.norm_pos_of_mem_nonvanishingLocus _ _ p he₂)
        (m₂'.norm_pos_of_mem_nonvanishingLocus _ _ p he₂)).ne']

/-- Tensor power `m.pow n` of a continuous metric `m` on `L.npow n`. -/
@[expose] noncomputable def pow (m : ContinuousMetric K L) : ∀ n : ℕ, ContinuousMetric K (L.npow n)
  | 0 => trivialMetric K X
  | n + 1 => (m.pow n).tensorProduct m

/-- Relative potentials scale linearly under tensor powers `m.pow n`. -/
theorem relPotential_pow (m₁ m₂ : ContinuousMetric K L) (n : ℕ) :
    (m₁.pow n).relPotential (m₂.pow n) = n • m₁.relPotential m₂ := by
  induction n with
  | zero =>
    change (trivialMetric K X).relPotential (trivialMetric K X) = 0 • _
    rw [relPotential_self, zero_smul]
  | succ n ih =>
    change ((m₁.pow n).tensorProduct m₁).relPotential ((m₂.pow n).tensorProduct m₂) = _
    rw [relPotential_tensorProduct, ih, succ_nsmul]

private theorem mem_nonvanishingLocus_pullbackSections {Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) {V : X.Opens} (s : Γ(L.obj, V)) {y : Y}
    (hφy : φ y ∈ L.obj.nonvanishingLocus s) :
    y ∈ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
      (φ.pullbackSections L.obj V s) := by
  let M : Y.Modules := (Scheme.Modules.pullback φ).obj L.obj
  obtain ⟨V_Y, t_Y, hyV⟩ := Scheme.Modules.exists_mem_trivialization M y
  let g_Y : Γ(M, V_Y) := Scheme.Modules.trivializationGenerator M t_Y
  obtain ⟨U_X, hUX, hφyUX, hUX_le⟩ := exists_isAffineOpen_mem_and_subset hφy
  obtain ⟨U_Y, hUY, hyUY, hUY_le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := V_Y ⊓ φ ⁻¹ᵁ U_X) ⟨hyV, hφyUX⟩
  have hUY_VY : U_Y ≤ V_Y := hUY_le.trans inf_le_left
  have hUY_UX : U_Y ≤ φ ⁻¹ᵁ U_X := hUY_le.trans inf_le_right
  have hUX_V : U_X ≤ V := hUX_le.trans (L.obj.nonvanishingLocus_le s)
  have hspan_X : Submodule.span Γ(X, U_X) {L.obj.presheaf.map (homOfLE hUX_V).op s} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff _ _).mpr <|
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hUX_le)
  let f : (U_Y : Scheme) ⟶ X := U_Y.ι ≫ φ
  have hf_pre : f ⁻¹ᵁ U_X = ⊤ := top_unique fun z _ ↦ hUY_UX z.2
  let : IsAffine U_Y := hUY
  have hspan_f := f.span_singleton_pullbackSections_eq_top L.obj hUX
    (by rw [hf_pre]; exact isAffineOpen_top _) hspan_X
  let g_top : Γ((Scheme.Modules.pullback U_Y.ι).obj M, ⊤) :=
    U_Y.ι.pullbackSectionsLE M U_Y ⊤ (by simp) (M.presheaf.map (homOfLE hUY_VY).op g_Y)
  have htop_le : ⊤ ≤ f ⁻¹ᵁ U_X := hf_pre.ge
  obtain ⟨c, hc⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan_f
    (((Scheme.Modules.pullback f).obj L.obj).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U_X ≤ ⊤)).op
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top))
  have hc_top := congrArg (((Scheme.Modules.pullback f).obj L.obj).presheaf.map
    (homOfLE htop_le).op) hc
  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    show homOfLE htop_le ≫ homOfLE (le_top : f ⁻¹ᵁ U_X ≤ ⊤) = 𝟙 ⊤ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hc_top
  have hinv := congrArg (((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) hc_top
  rw [Scheme.Modules.Hom.app_smul] at hinv
  have hcomp_id : ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top) = g_top := by
    change (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ ≫
      ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) g_top = g_top
    rw [← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      Scheme.Modules.Hom.id_app]; rfl
  rw [hcomp_id, ← Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_comp φ L.obj U_X U_Y.ι U_Y hUY_UX (by simp),
    Scheme.Hom.pullbackSectionsLE_map φ L.obj V U_Y (hUY_UX.trans (Set.preimage_mono hUX_V))
      (homOfLE hUX_V) hUY_UX s] at hinv
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (U_Y.ι.appLE U_Y ⊤ U_Y.ι_preimage_self.ge)).2
    (U_Y.toScheme.presheaf.map (homOfLE htop_le).op c)
  have hsmul : a • φ.pullbackSectionsLE L.obj V U_Y (hUY_UX.trans (Set.preimage_mono hUX_V)) s =
      M.presheaf.map (homOfLE hUY_VY).op g_Y :=
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M U_Y ⊤ rfl).1
      (by rw [map_smulₛₗ, ha]; exact hinv)
  change y ∈ M.nonvanishingLocus (φ.pullbackSections L.obj V s)
  have hy_pre : y ∈ φ ⁻¹ᵁ V := L.obj.nonvanishingLocus_le s hφy
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hy_pre]
  have hgerm := congrArg (M.presheaf.germ U_Y y hyUY) hsmul
  rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
    Scheme.Hom.pullbackSectionsLE_apply, TopCat.Presheaf.germ_res_apply] at hgerm
  have hgY : y ∈ M.nonvanishingLocus g_Y := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hyV
  refine (Submodule.span_singleton_eq_top_iff _ _).mpr fun z ↦ ?_
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
    ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hyV).mp hgY) z
  exact ⟨r * Y.presheaf.germ U_Y y hyUY a, by rw [mul_smul, hgerm, hr]⟩

/-- Functorial pullback `m.pullback φ` of a continuous metric along a `K`-morphism `φ : Y ⟶ X`. -/
noncomputable def pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] (m : ContinuousMetric K L) :
    ContinuousMetric K ((InvertibleSheaf.pullback φ).obj L) :=
  ofLocalBasis ((InvertibleSheaf.pullback φ).obj L) (ι := LocalFrame L) (fun i ↦ φ ⁻¹ᵁ i.1)
    (fun y ↦ by obtain ⟨V, e, hφy, he⟩ := exists_trivialization_nv L (φ y); exact ⟨⟨V, e, he⟩, hφy⟩)
    (fun i ↦ φ.pullbackSections L.obj i.1 i.2.1)
    (fun i _ hy ↦ mem_nonvanishingLocus_pullbackSections φ L i.2.1 (i.2.2 hy))
    (fun i p ↦ m.norm i.1 i.2.1 (φ.berkovichMap K p))
    (fun i p hp ↦ m.norm_pos_of_mem_nonvanishingLocus _ _ (φ.berkovichMap K p) (i.2.2 hp))
    (fun i ↦ (m.continuousOn_norm i.1 i.2.1).comp (φ.berkovichMap K).continuous.continuousOn
      fun _ hq ↦ hq)
    (fun i j W hi hj u p hpW hu ↦ by
      let Vij := i.1 ⊓ j.1; have hW_Vij : W ≤ φ ⁻¹ᵁ Vij := le_inf hi hj
      obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (le_nonvanishingLocus_res L (inf_le_left : Vij ≤ i.1) i.2.2)
        (L.obj.presheaf.map (homOfLE inf_le_right : Vij ⟶ j.1).op j.2.1)
      dsimp only at ha
      have hua : φ.appLE Vij W hW_Vij a = u := by
        apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          (le_nonvanishingLocus_res ((InvertibleSheaf.pullback φ).obj L) hi
            fun _ hy ↦ mem_nonvanishingLocus_pullbackSections φ L i.2.1 (i.2.2 hy))
        dsimp only
        have hpba := congrArg (φ.pullbackSectionsLE L.obj Vij W hW_Vij) ha
        rw [map_smulₛₗ, Scheme.Hom.pullbackSectionsLE_map φ L.obj i.1 W hi (homOfLE inf_le_left)
          hW_Vij i.2.1, Scheme.Hom.pullbackSectionsLE_map φ L.obj j.1 W hj (homOfLE inf_le_right)
          hW_Vij j.2.1, Scheme.Hom.pullbackSectionsLE_apply,
          Scheme.Hom.pullbackSectionsLE_apply] at hpba
        exact hpba.trans hu.symm
      have hφp : (φ.berkovichMap K p).point ∈ Vij := ⟨hi hpW, hj hpW⟩
      rw [← m.norm_res (inf_le_right : Vij ≤ j.1) _ _ hφp, ← ha, m.norm_smul,
        m.norm_res (inf_le_left : Vij ≤ i.1) _ _ hφp, Scheme.evalNorm_berkovichMap,
        ← Y.evalNorm_res hW_Vij (φ.app Vij a) hpW]
      change Y.evalNorm K W (φ.appLE Vij W hW_Vij a) p * _ = _; rw [hua])

/-- Evaluation of `(m.pullback φ).norm` on the pullback of a nonvanishing local section. -/
theorem pullback_norm_pullbackSections {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] (m : ContinuousMetric K L) {V : X.Opens} (e : Γ(L.obj, V))
    (he : V ≤ L.obj.nonvanishingLocus e) {p : Y.BerkovichAnalytification K} (hp : φ p.point ∈ V) :
    (m.pullback φ).norm (φ ⁻¹ᵁ V) (φ.pullbackSections L.obj V e) p =
      m.norm V e (φ.berkovichMap K p) := by
  dsimp only [pullback]
  exact ofLocalBasis_norm_apply _ _ _ _ _ _ _ _ _ (⟨V, e, he⟩ : LocalFrame L) hp

/-- Relative potentials pull back functorially along `φ.berkovichMap K`. -/
theorem relPotential_pullback {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X)
    [Scheme.Hom.IsOver φ (Spec (.of K))] (m₁ m₂ : ContinuousMetric K L) :
    (m₁.pullback φ).relPotential (m₂.pullback φ) =
      (m₁.relPotential m₂).comp (φ.berkovichMap K) := by
  ext p; obtain ⟨V, e, hφpV, he⟩ := exists_trivialization_nv L (φ p.point)
  rw [relPotential_apply_of_mem_nonvanishingLocus _ _
      (mem_nonvanishingLocus_pullbackSections φ L e (he hφpV)),
    ContinuousMap.comp_apply, relPotential_apply_of_mem_nonvanishingLocus _ _ (he hφpV),
    pullback_norm_pullbackSections φ m₁ e he hφpV, pullback_norm_pullbackSections φ m₂ e he hφpV]
end BasicAPI
/-- Under standard Lean axioms, nontriviality witness: `InvertibleSheaf.trivial (Spec K)` carries
distinct metrics. -/
instance instNontrivialTrivialSpec (K : Type u) [NormedField K] [IsUltrametricDist K] :
    Nontrivial (ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) := by
  let m₀ := trivialMetric K (Spec (.of K))
  refine ⟨⟨m₀, m₀.twist (ContinuousMap.const _ 1), fun h ↦ ?_⟩⟩
  have h0 : m₀.relPotential (m₀.twist (ContinuousMap.const _ 1)) = 0 :=
    h ▸ relPotential_self m₀
  rw [relPotential_twist] at h0
  exact one_ne_zero (α := ℝ)
    (congrArg (fun f : C((Spec (.of K)).BerkovichAnalytification K, ℝ) ↦ f default) h0)
end ContinuousMetric
end ContinuousMetricSection
end AlgebraicGeometry
