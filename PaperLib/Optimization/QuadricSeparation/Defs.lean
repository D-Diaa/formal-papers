module

public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Level-Set Separation of Quadrics, Equality $\mathcal{S}$-Lemma, and Joint Numerical Range

For real-valued functions and finite-dimensional inhomogeneous real quadratic forms
`Matrix.inhomogQuad Q b c`, this module develops the level-set separation theory of Nguyen, Chu,
and Sheu, the geometric characterization of the $\mathcal{S}$-lemma with equality, and the link
between level-set separation and planar non-convexity of the joint numerical range:

1. **Two-side Slater condition**:
   `Matrix.HasTwoSideSlater g` asserts `(∃ y, g y < 0) ∧ (∃ z, 0 < g z)`, with invariance under
   negation, nonzero scalar multiplication, equivalences, and affine equivalences.
2. **Level-set separation**:
   `Matrix.SeparatesSet g S` asserts that `S` admits a partition into nonempty subsets `Lneg` and
   `Lpos` on which `g u * g v < 0` for all `u ∈ Lneg` and `v ∈ Lpos`. Equivalently, `S` is disjoint
   from `{x | g x = 0}` and `g` attains both strictly negative and strictly positive values on `S`.
   We establish topological disconnectedness of `S` when `g` is continuous on `S`, invariance under
   nonzero scalings and equivalences, congruence on zero-level sets, and preservation under
   nondegenerate linear combinations `η * f + θ * g` on `{x | σ * f x = 0}`.
3. **Geometric $\mathcal{S}$-lemma with equality**:
   Under `Matrix.HasTwoSideSlater (Matrix.inhomogQuad B b b₀)` for symmetric matrices `A, B`, the
   implication `∀ x, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x` holds without any global
   Lagrange multiplier `lam : ℝ` satisfying `0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x`
   if and only if `inhomogQuad B b b₀` separates `{x | inhomogQuad A a a₀ x < 0}`
   (`Matrix.sLemma_equality_sep_iff`).
4. **Joint numerical range and rotated level-set separation**:
   for functions `f g : ι → ℝ` with planar range
   `Set.range (fun x ↦ ![f x, g x]) : Set (Fin 2 → ℝ)`,
   non-convexity whenever a shifted level set separates the other
   (`Matrix.not_convex_jointQuadRange_of_separatesSet`), and the converse existence of a shifted
   and rotated level-set separation whenever the range fails to be convex
   (`Matrix.exists_rotated_separatesSet_of_not_convex_jointQuadRange`).
5. **Concrete `Fin 2` witnesses**:
   explicit two-dimensional inhomogeneous quadratic witnesses exercising positive separation,
   failure of separation on disjoint level sets, and necessity of `Matrix.HasTwoSideSlater` in the
   equality $\mathcal{S}$-lemma.

## Main declarations

- `Matrix.HasTwoSideSlater`, `Matrix.hasTwoSideSlater_def`, `Matrix.hasTwoSideSlater_iff`,
  `Matrix.HasTwoSideSlater.exists_lt_zero`, `Matrix.HasTwoSideSlater.exists_pos`,
  `Matrix.HasTwoSideSlater.neg`, `Matrix.HasTwoSideSlater.const_mul_iff`,
  `Matrix.HasTwoSideSlater.comp_equiv`, `Matrix.HasTwoSideSlater.comp_affineEquiv`,
  `Matrix.hasTwoSideSlater_inhomogQuad_neg_iff`: two-side Slater strict sign condition.
- `Matrix.SeparatesSet`, `Matrix.separatesSet_def`, `Matrix.separatesSet_iff`,
  `Matrix.separatesSet_iff_inter_eq_empty`, `Matrix.separatesSet_iff_exists_mul_neg`,
  `Matrix.SeparatesSet.nonempty`, `Matrix.SeparatesSet.hasTwoSideSlater`,
  `Matrix.SeparatesSet.disjoint_zero`, `Matrix.SeparatesSet.inter_zero_eq_empty`,
  `Matrix.SeparatesSet.subset_compl_of_eq_zero`, `Matrix.SeparatesSet.ne_zero_of_mem`,
  `Matrix.SeparatesSet.mono_of_disjoint`, `Matrix.SeparatesSet.not_isPreconnected`,
  `Matrix.separatesSet_neg_left`, `Matrix.separatesSet_const_mul_left`,
  `Matrix.separatesSet_preimage_equiv`, `Matrix.separatesSet_affineEquiv_iff`,
  `Matrix.separatesSet_congr`, `Matrix.separatesSet_zero_congr`,
  `Matrix.separatesSet_sub_mul_zero_iff`, `Matrix.separatesSet_add_mul_zero_iff`,
  `Matrix.separatesSet_linear_comb_zero_iff`, `Matrix.separatesSet_linear_comb_zero`: level-set
  separation predicate and algebraic/topological properties.
- `Matrix.SeparatesSet.nonneg_and_not_exists_add_mul_nonneg`, `Matrix.sLemma_equality_sep_iff`,
  `Matrix.sLemma_equality_iff_of_not_separatesSet`: geometric $\mathcal{S}$-lemma with equality.
- `Matrix.not_convex_jointQuadRange_of_separatesSet`,
  `Matrix.not_convex_jointQuadRange_of_separatesSet_symm`,
  `Matrix.not_convex_jointQuadRange_of_separatesSet_or`,
  `Matrix.exists_rotated_separatesSet_of_not_convex_jointQuadRange`,
  `Matrix.not_convex_jointQuadRange_iff_exists_rotated_separatesSet`: rotated level-set separation
  characterization of planar joint-range non-convexity on `Set.range fun x ↦ ![f x, g x]`.
- `Matrix.exists_separatesSet_and_sLemma_equality_witness_fin_two`,
  `Matrix.exists_not_separatesSet_disjoint_witness_fin_two`,
  `Matrix.exists_sLemma_equality_slater_sharpness_fin_two`: concrete `Fin 2` witnesses.
-/

public section

open Set
open scoped Matrix

namespace Matrix

/-! ### Two-Side Slater Condition -/

section TwoSideSlater

variable {α β : Type*}

/-- A real-valued function `g : α → ℝ` satisfies the *two-side Slater condition* if it attains both
strictly negative and strictly positive values on `α`. -/
def HasTwoSideSlater (g : α → ℝ) : Prop :=
  (∃ y : α, g y < 0) ∧ (∃ z : α, 0 < g z)

/-- Definitional expansion of `Matrix.HasTwoSideSlater`. -/
lemma hasTwoSideSlater_def (g : α → ℝ) :
    HasTwoSideSlater g = ((∃ y : α, g y < 0) ∧ (∃ z : α, 0 < g z)) := by
  rfl

@[simp, grind =]
theorem hasTwoSideSlater_iff {g : α → ℝ} :
    HasTwoSideSlater g ↔ (∃ y : α, g y < 0) ∧ (∃ z : α, 0 < g z) := by
  rfl

/-- Strict negative witness extracted from `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.exists_lt_zero {g : α → ℝ} (h : HasTwoSideSlater g) :
    ∃ y : α, g y < 0 := by
  exact h.1

/-- Strict positive witness extracted from `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.exists_pos {g : α → ℝ} (h : HasTwoSideSlater g) :
    ∃ z : α, 0 < g z := by
  exact h.2

/-- Negating a function preserves `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.neg {g : α → ℝ} :
    HasTwoSideSlater (fun x ↦ -g x) ↔ HasTwoSideSlater g := by
  simp only [hasTwoSideSlater_iff, neg_lt_zero, Left.neg_pos_iff]
  exact and_comm

/-- Multiplying by a nonzero real constant preserves `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.const_mul_iff {g : α → ℝ} {c : ℝ} (hc : c ≠ 0) :
    HasTwoSideSlater (fun x ↦ c * g x) ↔ HasTwoSideSlater g := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · refine ⟨fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨z, ?_⟩, ⟨y, ?_⟩⟩,
      fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨z, ?_⟩, ⟨y, ?_⟩⟩⟩
    · nlinarith
    · nlinarith
    · exact mul_neg_of_neg_of_pos hc_neg hz
    · exact mul_pos_of_neg_of_neg hc_neg hy
  · exact absurd rfl hc
  · refine ⟨fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨y, ?_⟩, ⟨z, ?_⟩⟩,
      fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨y, ?_⟩, ⟨z, ?_⟩⟩⟩
    · nlinarith
    · nlinarith
    · exact mul_neg_of_pos_of_neg hc_pos hy
    · exact mul_pos hc_pos hz

/-- Precomposing with an equivalence preserves `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.comp_equiv {g : α → ℝ} (e : β ≃ α) :
    HasTwoSideSlater (g ∘ e) ↔ HasTwoSideSlater g := by
  simp only [hasTwoSideSlater_iff, Function.comp_apply]
  exact ⟨fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨e y, hy⟩, ⟨e z, hz⟩⟩,
    fun ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ ↦ ⟨⟨e.symm y, by simpa using hy⟩, ⟨e.symm z, by simpa using hz⟩⟩⟩

/-- Precomposing with a real affine equivalence preserves `Matrix.HasTwoSideSlater`. -/
theorem HasTwoSideSlater.comp_affineEquiv {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    {g : P₂ → ℝ} (e : P₁ ≃ᵃ[ℝ] P₂) :
    HasTwoSideSlater (g ∘ e) ↔ HasTwoSideSlater g :=
  HasTwoSideSlater.comp_equiv e.toEquiv

/-- Negating all coefficients of `Matrix.inhomogQuad` preserves `Matrix.HasTwoSideSlater`. -/
theorem hasTwoSideSlater_inhomogQuad_neg_iff {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} {b : n → ℝ} {b₀ : ℝ} :
    HasTwoSideSlater (inhomogQuad (-B) (-b) (-b₀)) ↔
      HasTwoSideSlater (inhomogQuad B b b₀) := by
  have hneg : inhomogQuad (-B) (-b) (-b₀) = fun x ↦ -inhomogQuad B b b₀ x := by
    ext x
    exact inhomogQuad_neg B b b₀ x
  rw [hneg]
  exact HasTwoSideSlater.neg

end TwoSideSlater

/-! ### Level-Set Separation -/

section SeparatesSet

variable {α β : Type*}

/-- The zero-level set `{x | g x = 0}` *separates* a subset `S : Set α` if `S` is the union of two
nonempty subsets `Lneg` and `Lpos` on which `g` takes strictly opposite signs (`g u * g v < 0` for
all `u ∈ Lneg` and `v ∈ Lpos`). -/
def SeparatesSet (g : α → ℝ) (S : Set α) : Prop :=
  ∃ Lneg Lpos : Set α, Lneg.Nonempty ∧ Lpos.Nonempty ∧ Lneg ∪ Lpos = S ∧
    ∀ u ∈ Lneg, ∀ v ∈ Lpos, g u * g v < 0

/-- Definitional expansion of `Matrix.SeparatesSet`. -/
lemma separatesSet_def (g : α → ℝ) (S : Set α) :
    SeparatesSet g S =
      (∃ Lneg Lpos : Set α, Lneg.Nonempty ∧ Lpos.Nonempty ∧ Lneg ∪ Lpos = S ∧
        ∀ u ∈ Lneg, ∀ v ∈ Lpos, g u * g v < 0) := by
  rfl

/-- Pointwise sign characterization of `Matrix.SeparatesSet`: `{x | g x = 0}` separates `S` if and
only if `S` is disjoint from `{x | g x = 0}` and `g` takes both strictly negative and strictly
positive values on `S`. -/
theorem separatesSet_iff {g : α → ℝ} {S : Set α} :
    SeparatesSet g S ↔
      Disjoint S {x | g x = 0} ∧ (∃ u ∈ S, g u < 0) ∧ (∃ v ∈ S, 0 < g v) := by
  constructor
  · rintro ⟨Lneg, Lpos, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hunion, hmul⟩
    have hu₀S : u₀ ∈ S := hunion ▸ Or.inl hu₀
    have hv₀S : v₀ ∈ S := hunion ▸ Or.inr hv₀
    refine ⟨Set.disjoint_left.mpr fun x hxS hgx ↦ ?_, ?_⟩
    · have hx_union : x ∈ Lneg ∪ Lpos := hunion.symm ▸ hxS
      rcases hx_union with hx | hx
      · have hlt := hmul x hx v₀ hv₀
        rw [hgx, zero_mul] at hlt
        exact lt_irrefl 0 hlt
      · have hlt := hmul u₀ hu₀ x hx
        rw [hgx, mul_zero] at hlt
        exact lt_irrefl 0 hlt
    · rcases mul_neg_iff.mp (hmul u₀ hu₀ v₀ hv₀) with ⟨hu_pos, hv_neg⟩ | ⟨hu_neg, hv_pos⟩
      · exact ⟨⟨v₀, hv₀S, hv_neg⟩, ⟨u₀, hu₀S, hu_pos⟩⟩
      · exact ⟨⟨u₀, hu₀S, hu_neg⟩, ⟨v₀, hv₀S, hv_pos⟩⟩
  · rintro ⟨hdisj, ⟨u₀, hu₀S, hu₀⟩, ⟨v₀, hv₀S, hv₀⟩⟩
    refine ⟨S ∩ {x | g x < 0}, S ∩ {x | 0 < g x}, ⟨u₀, hu₀S, hu₀⟩, ⟨v₀, hv₀S, hv₀⟩, ?_,
      fun u hu v hv ↦ mul_neg_of_neg_of_pos hu.2 hv.2⟩
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hxS ↦ ?_⟩
    have hne : g x ≠ 0 := Set.disjoint_left.mp hdisj hxS
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hxS, hlt⟩
    · exact Or.inr ⟨hxS, hgt⟩

/-- Set-intersection reformulation of `Matrix.SeparatesSet`: `{x | g x = 0}` separates `S` if and
only if `S ∩ {x | g x = 0} = ∅` and both `S ∩ {x | g x < 0}` and `S ∩ {x | 0 < g x}` are
nonempty. -/
theorem separatesSet_iff_inter_eq_empty {g : α → ℝ} {S : Set α} :
    SeparatesSet g S ↔
      S ∩ {x | g x = 0} = ∅ ∧ (S ∩ {x | g x < 0}).Nonempty ∧ (S ∩ {x | 0 < g x}).Nonempty := by
  rw [separatesSet_iff, Set.disjoint_iff_inter_eq_empty]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun ⟨u, huS, hu⟩ ↦ ⟨u, huS, hu⟩, fun ⟨u, huS, hu⟩ ↦ ⟨u, huS, hu⟩⟩
  · exact ⟨fun ⟨v, hvS, hv⟩ ↦ ⟨v, hvS, hv⟩, fun ⟨v, hvS, hv⟩ ↦ ⟨v, hvS, hv⟩⟩

/-- Product-sign characterization of `Matrix.SeparatesSet`: `{x | g x = 0}` separates `S` if and
only if `S` is disjoint from `{x | g x = 0}` and there exist `u, v ∈ S` with `g u * g v < 0`. -/
theorem separatesSet_iff_exists_mul_neg {g : α → ℝ} {S : Set α} :
    SeparatesSet g S ↔
      Disjoint S {x | g x = 0} ∧ ∃ u ∈ S, ∃ v ∈ S, g u * g v < 0 := by
  rw [separatesSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨⟨u, huS, hu⟩, ⟨v, hvS, hv⟩⟩ ↦
    ⟨u, huS, v, hvS, mul_neg_of_neg_of_pos hu hv⟩, fun ⟨u, huS, v, hvS, hmul⟩ ↦ ?_⟩
  rcases mul_neg_iff.mp hmul with ⟨hu_pos, hv_neg⟩ | ⟨hu_neg, hv_pos⟩
  · exact ⟨⟨v, hvS, hv_neg⟩, ⟨u, huS, hu_pos⟩⟩
  · exact ⟨⟨u, huS, hu_neg⟩, ⟨v, hvS, hv_pos⟩⟩

/-- Any set separated by a level set is nonempty. -/
theorem SeparatesSet.nonempty {g : α → ℝ} {S : Set α} (h : SeparatesSet g S) : S.Nonempty := by
  obtain ⟨_, ⟨u, huS, _⟩, _⟩ := separatesSet_iff.mp h
  exact ⟨u, huS⟩

/-- If `{x | g x = 0}` separates `S`, then `g` satisfies `Matrix.HasTwoSideSlater`. -/
theorem SeparatesSet.hasTwoSideSlater {g : α → ℝ} {S : Set α} (h : SeparatesSet g S) :
    HasTwoSideSlater g := by
  obtain ⟨_, ⟨u, _, hu⟩, ⟨v, _, hv⟩⟩ := separatesSet_iff.mp h
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- If `{x | g x = 0}` separates `S`, then `S` is disjoint from `{x | g x = 0}`. -/
theorem SeparatesSet.disjoint_zero {g : α → ℝ} {S : Set α} (h : SeparatesSet g S) :
    Disjoint S {x | g x = 0} :=
  (separatesSet_iff.mp h).1

/-- If `{x | g x = 0}` separates `S`, then `S ∩ {x | g x = 0} = ∅`. -/
theorem SeparatesSet.inter_zero_eq_empty {g : α → ℝ} {S : Set α} (h : SeparatesSet g S) :
    S ∩ {x | g x = 0} = ∅ :=
  (separatesSet_iff_inter_eq_empty.mp h).1

/-- If `{x | g x = 0}` separates `S`, then `{x | g x = 0} ⊆ Sᶜ`. -/
theorem SeparatesSet.subset_compl_of_eq_zero {g : α → ℝ} {S : Set α} (h : SeparatesSet g S) :
    {x | g x = 0} ⊆ Sᶜ :=
  h.disjoint_zero.symm.subset_compl_right

/-- Every element of a set `S` separated by `{x | g x = 0}` has nonzero `g`-value. -/
theorem SeparatesSet.ne_zero_of_mem {g : α → ℝ} {S : Set α} (h : SeparatesSet g S)
    {x : α} (hx : x ∈ S) : g x ≠ 0 :=
  Set.disjoint_left.mp h.disjoint_zero hx

/-- Upward transfer of `Matrix.SeparatesSet` along `S₁ ⊆ S₂` when `S₂` remains disjoint from
`{x | g x = 0}`. -/
theorem SeparatesSet.mono_of_disjoint {g : α → ℝ} {S₁ S₂ : Set α} (h : SeparatesSet g S₁)
    (hsub : S₁ ⊆ S₂) (hdisj : Disjoint S₂ {x | g x = 0}) : SeparatesSet g S₂ := by
  obtain ⟨_, ⟨u, huS₁, hu⟩, ⟨v, hvS₁, hv⟩⟩ := separatesSet_iff.mp h
  exact separatesSet_iff.mpr ⟨hdisj, ⟨u, hsub huS₁, hu⟩, ⟨v, hsub hvS₁, hv⟩⟩

/-- If `g` is continuous on `S` and `{x | g x = 0}` separates `S`, then `S` is not preconnected. -/
theorem SeparatesSet.not_isPreconnected [TopologicalSpace α] {g : α → ℝ} {S : Set α}
    (hg : ContinuousOn g S) (h : SeparatesSet g S) : ¬ IsPreconnected S := by
  intro hpre
  obtain ⟨hdisj, ⟨u₀, hu₀S, hu₀⟩, ⟨v₀, hv₀S, hv₀⟩⟩ := separatesSet_iff.mp h
  obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hg {r : ℝ | r < 0} isOpen_Iio
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hg {r : ℝ | 0 < r} isOpen_Ioi
  have hU_mem : ∀ x : α, g x < 0 ∧ x ∈ S ↔ x ∈ U ∧ x ∈ S := Set.ext_iff.mp hU_eq
  have hV_mem : ∀ x : α, 0 < g x ∧ x ∈ S ↔ x ∈ V ∧ x ∈ S := Set.ext_iff.mp hV_eq
  have hsub : S ⊆ U ∪ V := fun x hxS ↦ by
    rcases lt_or_gt_of_ne (Set.disjoint_left.mp hdisj hxS) with hlt | hgt
    · exact Or.inl ((hU_mem x).mp ⟨hlt, hxS⟩).1
    · exact Or.inr ((hV_mem x).mp ⟨hgt, hxS⟩).1
  have hSU : (S ∩ U).Nonempty := ⟨u₀, hu₀S, ((hU_mem u₀).mp ⟨hu₀, hu₀S⟩).1⟩
  have hSV : (S ∩ V).Nonempty := ⟨v₀, hv₀S, ((hV_mem v₀).mp ⟨hv₀, hv₀S⟩).1⟩
  obtain ⟨w, hwS, hwU, hwV⟩ := hpre U V hU_open hV_open hsub hSU hSV
  exact lt_asymm ((hU_mem w).mpr ⟨hwU, hwS⟩).1 ((hV_mem w).mpr ⟨hwV, hwS⟩).1

/-- Negating the separating function preserves `Matrix.SeparatesSet`. -/
@[simp]
theorem separatesSet_neg_left {g : α → ℝ} {S : Set α} :
    SeparatesSet (fun x ↦ -g x) S ↔ SeparatesSet g S := by
  simp only [separatesSet_iff_exists_mul_neg, neg_eq_zero, neg_mul_neg]

/-- Scaling the separating function by a nonzero constant preserves `Matrix.SeparatesSet`. -/
theorem separatesSet_const_mul_left {g : α → ℝ} {S : Set α} {θ : ℝ} (hθ : θ ≠ 0) :
    SeparatesSet (fun x ↦ θ * g x) S ↔ SeparatesSet g S := by
  have hsq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  have hzero : {x : α | θ * g x = 0} = {x : α | g x = 0} := by
    ext x
    exact mul_eq_zero_iff_left hθ
  rw [separatesSet_iff_exists_mul_neg, separatesSet_iff_exists_mul_neg, hzero]
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
    exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmul : θ * g u * (θ * g v) = θ ^ 2 * (g u * g v) := by ring
  rw [hmul]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hsq h⟩

/-- Preimage invariance of `Matrix.SeparatesSet` under an equivalence `e : β ≃ α`. -/
theorem separatesSet_preimage_equiv {g : α → ℝ} {S : Set α} (e : β ≃ α) :
    SeparatesSet (g ∘ e) (e ⁻¹' S) ↔ SeparatesSet g S := by
  rw [separatesSet_iff_exists_mul_neg, separatesSet_iff_exists_mul_neg]
  refine and_congr ?_ ?_
  · refine ⟨fun h ↦ Set.disjoint_left.mpr fun x hxS hgx ↦ ?_,
      fun h ↦ Set.disjoint_left.mpr fun y hyS hgy ↦ Set.disjoint_left.mp h hyS hgy⟩
    have hmem : e.symm x ∈ e ⁻¹' S := by simpa using hxS
    have hzero : (g ∘ e) (e.symm x) = 0 := by simpa using hgx
    exact Set.disjoint_left.mp h hmem hzero
  · refine ⟨fun ⟨u, huS, v, hvS, hmul⟩ ↦ ⟨e u, huS, e v, hvS, hmul⟩,
      fun ⟨u, huS, v, hvS, hmul⟩ ↦ ⟨e.symm u, by simpa using huS, e.symm v, by simpa using hvS,
        by simpa using hmul⟩⟩

/-- Preimage invariance of `Matrix.SeparatesSet` under a real affine equivalence. -/
theorem separatesSet_affineEquiv_iff {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    {g : P₂ → ℝ} {S : Set P₂} (e : P₁ ≃ᵃ[ℝ] P₂) :
    SeparatesSet (g ∘ e) (e ⁻¹' S) ↔ SeparatesSet g S :=
  separatesSet_preimage_equiv e.toEquiv

/-- Two functions that agree on `S` separate `S` equivalently. -/
theorem separatesSet_congr {g₁ g₂ : α → ℝ} {S : Set α} (h : ∀ x ∈ S, g₁ x = g₂ x) :
    SeparatesSet g₁ S ↔ SeparatesSet g₂ S := by
  rw [separatesSet_iff_exists_mul_neg, separatesSet_iff_exists_mul_neg]
  refine and_congr ?_ ?_
  · refine ⟨fun hd ↦ Set.disjoint_left.mpr fun x hxS hx2 ↦
      Set.disjoint_left.mp hd hxS ((h x hxS).trans hx2),
      fun hd ↦ Set.disjoint_left.mpr fun x hxS hx1 ↦
      Set.disjoint_left.mp hd hxS ((h x hxS).symm.trans hx1)⟩
  · refine exists_congr fun u ↦ and_congr_right fun huS ↦
      exists_congr fun v ↦ and_congr_right fun hvS ↦ ?_
    rw [h u huS, h v hvS]

/-- Two functions that agree on `{x | f x = 0}` separate `{x | f x = 0}` equivalently. -/
theorem separatesSet_zero_congr {f g₁ g₂ : α → ℝ} (h : ∀ x : α, f x = 0 → g₁ x = g₂ x) :
    SeparatesSet g₁ {x | f x = 0} ↔ SeparatesSet g₂ {x | f x = 0} :=
  separatesSet_congr h

/-- Subtracting a scalar multiple of `f` from `g` preserves separation of `{x | f x = 0}`. -/
theorem separatesSet_sub_mul_zero_iff {f g : α → ℝ} (lam : ℝ) :
    SeparatesSet (fun x ↦ g x - lam * f x) {x | f x = 0} ↔ SeparatesSet g {x | f x = 0} :=
  separatesSet_zero_congr fun x hx ↦ by rw [hx, mul_zero, sub_zero]

/-- Adding a scalar multiple of `f` to `g` preserves separation of `{x | f x = 0}`. -/
theorem separatesSet_add_mul_zero_iff {f g : α → ℝ} (lam : ℝ) :
    SeparatesSet (fun x ↦ g x + lam * f x) {x | f x = 0} ↔ SeparatesSet g {x | f x = 0} :=
  separatesSet_zero_congr fun x hx ↦ by rw [hx, mul_zero, add_zero]

/-- Nondegenerate linear-combination equivalence for zero-level separation (Nguyen--Chu--Sheu):
for `θ ≠ 0` and `σ ≠ 0`, `{x | η * f x + θ * g x = 0}` separates `{x | σ * f x = 0}` if and only if
`{x | g x = 0}` separates `{x | f x = 0}`. -/
theorem separatesSet_linear_comb_zero_iff {f g : α → ℝ} {η θ σ : ℝ} (hθ : θ ≠ 0) (hσ : σ ≠ 0) :
    SeparatesSet (fun x ↦ η * f x + θ * g x) {x | σ * f x = 0} ↔ SeparatesSet g {x | f x = 0} := by
  have hset : {x : α | σ * f x = 0} = {x : α | f x = 0} := by
    ext x
    exact mul_eq_zero_iff_left hσ
  rw [hset]
  refine (separatesSet_zero_congr (g₂ := fun x ↦ θ * g x) fun x hx ↦ ?_).trans
    (separatesSet_const_mul_left hθ)
  rw [hx, mul_zero, zero_add]

/-- Nondegenerate linear combinations preserve zero-level separation (Nguyen--Chu--Sheu): if
`{x | g x = 0}` separates `{x | f x = 0}`, then `{x | η * f x + θ * g x = 0}` separates
`{x | σ * f x = 0}` whenever `θ ≠ 0` and `σ ≠ 0`. -/
theorem separatesSet_linear_comb_zero {f g : α → ℝ} {η θ σ : ℝ}
    (h : SeparatesSet g {x | f x = 0}) (hθ : θ ≠ 0) (hσ : σ ≠ 0) :
    SeparatesSet (fun x ↦ η * f x + θ * g x) {x | σ * f x = 0} :=
  (separatesSet_linear_comb_zero_iff hθ hσ).mpr h

end SeparatesSet

/-! ### Geometric $\mathcal{S}$-Lemma with Equality -/

section EqualitySLemma

/-- General obstruction to the $\mathcal{S}$-lemma with equality: for arbitrary functions
`f g : α → ℝ`, if `{x | g x = 0}` separates `{x | f x < 0}`, then `0 ≤ f x` whenever `g x = 0`,
yet no multiplier `lam : ℝ` satisfies `0 ≤ f x + lam * g x` for all `x`. -/
theorem SeparatesSet.nonneg_and_not_exists_add_mul_nonneg {α : Type*} {f g : α → ℝ}
    (h : SeparatesSet g {x : α | f x < 0}) :
    (∀ x : α, g x = 0 → 0 ≤ f x) ∧ ¬ ∃ lam : ℝ, ∀ x : α, 0 ≤ f x + lam * g x := by
  obtain ⟨hdisj, ⟨u, hu_f, hu_g⟩, ⟨v, hv_f, hv_g⟩⟩ := separatesSet_iff.mp h
  refine ⟨fun x hgx ↦ ?_, ?_⟩
  · by_contra! hfx
    exact Set.disjoint_left.mp hdisj hfx hgx
  · rintro ⟨lam, hlam⟩
    by_cases hlam0 : 0 ≤ lam
    · have hle := hlam u
      have hmul : lam * g u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0 (le_of_lt hu_g)
      linarith [ (show f u < 0 from hu_f) ]
    · push Not at hlam0
      have hle := hlam v
      have hmul : lam * g v < 0 := mul_neg_of_neg_of_pos hlam0 hv_g
      linarith [ (show f v < 0 from hv_f) ]

/-- **Geometric $\mathcal{S}$-lemma with equality (Nguyen--Sheu)**: for symmetric matrices
`A B : Matrix n n ℝ` whose constraint quadric `inhomogQuad B b b₀` satisfies
`Matrix.HasTwoSideSlater`, the equality implication
`∀ x, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x` holds while the global multiplier
certificate `∃ lam : ℝ, ∀ x, 0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x` fails if and
only if `{x | inhomogQuad B b b₀ x = 0}` separates `{x | inhomogQuad A a a₀ x < 0}`. -/
theorem sLemma_equality_sep_iff {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {a₀ b₀ : ℝ}
    (hSlater : HasTwoSideSlater (inhomogQuad B b b₀)) :
    ((∀ x : n → ℝ, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x) ∧
      ¬ ∃ lam : ℝ, ∀ x : n → ℝ,
        0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x) ↔
      SeparatesSet (inhomogQuad B b b₀) {x : n → ℝ | inhomogQuad A a a₀ x < 0} := by
  refine ⟨fun ⟨hE1, hnotE2⟩ ↦ separatesSet_iff.mpr ⟨?_, ?_, ?_⟩,
    SeparatesSet.nonneg_and_not_exists_add_mul_nonneg⟩
  · refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
    exact not_le_of_gt hxA (hE1 x hxB)
  · have hex_le : ∃ u : n → ℝ, inhomogQuad A a a₀ u < 0 ∧ inhomogQuad B b b₀ u ≤ 0 := by
      by_contra hno
      obtain ⟨lam, _, hlam⟩ :=
        (sLemma_inhomog_not_exists_lt_iff hA hB hSlater.exists_lt_zero).mp hno
      exact hnotE2 ⟨lam, hlam⟩
    obtain ⟨u, huA, huB⟩ := hex_le
    refine ⟨u, huA, lt_of_le_of_ne huB fun huB0 ↦ ?_⟩
    exact not_le_of_gt huA (hE1 u huB0)
  · obtain ⟨z, hz⟩ := hSlater.exists_pos
    have hSlater_neg : ∃ z₀ : n → ℝ, inhomogQuad (-B) (-b) (-b₀) z₀ < 0 :=
      ⟨z, by rw [inhomogQuad_neg]; linarith⟩
    have hex_le : ∃ v : n → ℝ, inhomogQuad A a a₀ v < 0 ∧ inhomogQuad (-B) (-b) (-b₀) v ≤ 0 := by
      by_contra hno
      obtain ⟨mu, _, hmu⟩ :=
        (sLemma_inhomog_not_exists_lt_iff hA hB.neg hSlater_neg).mp hno
      refine hnotE2 ⟨-mu, fun x ↦ ?_⟩
      have hx := hmu x
      rw [inhomogQuad_neg] at hx
      linarith
    obtain ⟨v, hvA, hvB_neg⟩ := hex_le
    rw [inhomogQuad_neg] at hvB_neg
    have hvB : 0 ≤ inhomogQuad B b b₀ v := by linarith
    refine ⟨v, hvA, lt_of_le_of_ne hvB fun hvB0 ↦ ?_⟩
    exact not_le_of_gt hvA (hE1 v hvB0.symm)

/-- **$\mathcal{S}$-lemma with equality under non-separation**: when `inhomogQuad B b b₀` satisfies
`Matrix.HasTwoSideSlater` and does not separate `{x | inhomogQuad A a a₀ x < 0}`, nonnegativity of
`inhomogQuad A a a₀` on `{x | inhomogQuad B b b₀ x = 0}` is equivalent to existence of an
unconstrained multiplier `lam : ℝ` with `0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x` for
all `x`. -/
theorem sLemma_equality_iff_of_not_separatesSet {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {a₀ b₀ : ℝ}
    (hSlater : HasTwoSideSlater (inhomogQuad B b b₀))
    (hnotSep : ¬ SeparatesSet (inhomogQuad B b b₀) {x : n → ℝ | inhomogQuad A a a₀ x < 0}) :
    (∀ x : n → ℝ, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x) ↔
      ∃ lam : ℝ, ∀ x : n → ℝ,
        0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x := by
  refine ⟨fun hE1 ↦ ?_, fun ⟨lam, hlam⟩ x hxB ↦ ?_⟩
  · by_contra hnotE2
    exact hnotSep ((sLemma_equality_sep_iff hA hB hSlater).mp ⟨hE1, hnotE2⟩)
  · have hx := hlam x
    rw [hxB, mul_zero, add_zero] at hx
    exact hx

end EqualitySLemma

/-! ### Joint Numerical Range and Non-Convexity Rotated Separation Lemma -/

section JointQuadRange

variable {ι : Type*}

private lemma mem_range_pair_iff_coords {f g : ι → ℝ} {z : Fin 2 → ℝ} :
    z ∈ Set.range (fun x ↦ ![f x, g x]) ↔ ∃ x : ι, f x = z 0 ∧ g x = z 1 := by
  refine exists_congr fun x ↦ ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · exact ⟨congrFun h 0, congrFun h 1⟩
  · ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma image_mulVec_add_range_pair (f g : ι → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    (fun z ↦ M *ᵥ z + c) '' Set.range (fun x ↦ ![f x, g x]) =
      Set.range fun x ↦
        ![M 0 0 * f x + M 0 1 * g x + c 0, M 1 0 * f x + M 1 1 * g x + c 1] := by
  ext w
  simp only [mem_image, mem_range]
  refine ⟨fun ⟨_, ⟨x, rfl⟩, hw⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨![f x, g x], ⟨x, rfl⟩, ?_⟩⟩
  · rw [← hw]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← hx]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- If `{x | g x - β = 0}` separates `{x | f x - α = 0}`, then the planar range
`Set.range fun x ↦ ![f x, g x]` is not convex, because `![α, β]` lies on the segment between two
points of the range while being omitted from it. -/
theorem not_convex_jointQuadRange_of_separatesSet {f g : ι → ℝ} {α β : ℝ}
    (h : SeparatesSet (fun x ↦ g x - β) {x : ι | f x - α = 0}) :
    ¬ Convex ℝ (Set.range fun x : ι ↦ ![f x, g x]) := by
  intro hconv
  obtain ⟨hdisj, ⟨u, hu_f, hu_g⟩, ⟨v, hv_f, hv_g⟩⟩ := separatesSet_iff.mp h
  have hfu : f u = α := sub_eq_zero.mp hu_f
  have hfv : f v = α := sub_eq_zero.mp hv_f
  have hgu : g u < β := sub_lt_zero.mp hu_g
  have hgv : β < g v := sub_pos.mp hv_g
  have hdiff_pos : 0 < g v - g u := by linarith
  let t₁ : ℝ := (g v - β) / (g v - g u)
  let t₂ : ℝ := (β - g u) / (g v - g u)
  have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (le_of_lt hdiff_pos)
  have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) (le_of_lt hdiff_pos)
  have hsum : t₁ + t₂ = 1 := by
    dsimp [t₁, t₂]
    rw [← add_div, sub_add_sub_cancel, div_self hdiff_pos.ne']
  have hmem := hconv ⟨u, rfl⟩ ⟨v, rfl⟩ ht₁ ht₂ hsum
  have hcomb : t₁ • ![f u, g u] + t₂ • ![f v, g v] = ![α, β] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_zero, hfu, hfv]
      calc t₁ * α + t₂ * α = (t₁ + t₂) * α := by ring
        _ = α := by rw [hsum, one_mul]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val_one,
        cons_val_fin_one]
      dsimp [t₁, t₂]
      field_simp [hdiff_pos.ne']
      ring
  rw [hcomb] at hmem
  obtain ⟨w, hw_f, hw_g⟩ := mem_range_pair_iff_coords.mp hmem
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hw_f hw_g
  exact Set.disjoint_left.mp hdisj (sub_eq_zero.mpr hw_f) (sub_eq_zero.mpr hw_g)

/-- Symmetric counterpart of `Matrix.not_convex_jointQuadRange_of_separatesSet`: if
`{x | f x - α = 0}` separates `{x | g x - β = 0}`, then the planar range
`Set.range fun x ↦ ![f x, g x]` is not convex. -/
theorem not_convex_jointQuadRange_of_separatesSet_symm {f g : ι → ℝ} {α β : ℝ}
    (h : SeparatesSet (fun x ↦ f x - α) {x : ι | g x - β = 0}) :
    ¬ Convex ℝ (Set.range fun x : ι ↦ ![f x, g x]) := by
  intro hconv
  let swapMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hlin : (⇑(Matrix.toLin' swapMat)) = fun z ↦ swapMat *ᵥ z + 0 := by
    ext z i
    simp [Matrix.toLin'_apply]
  have himg : (Matrix.toLin' swapMat) '' Set.range (fun x ↦ ![f x, g x]) =
      Set.range (fun x ↦ ![g x, f x]) := by
    rw [hlin, image_mulVec_add_range_pair]
    congr 1
    ext x i
    fin_cases i <;> simp [swapMat]
  have hconv_gf : Convex ℝ (Set.range fun x : ι ↦ ![g x, f x]) :=
    himg ▸ hconv.linear_image (Matrix.toLin' swapMat)
  exact not_convex_jointQuadRange_of_separatesSet h hconv_gf

/-- Disjunctive non-convexity criterion: if either `{x | g x - β = 0}` separates
`{x | f x - α = 0}` or `{x | f x - α = 0}` separates `{x | g x - β = 0}`, then
`Set.range fun x ↦ ![f x, g x]` is not convex. -/
theorem not_convex_jointQuadRange_of_separatesSet_or {f g : ι → ℝ} {α β : ℝ}
    (h : SeparatesSet (fun x ↦ g x - β) {x : ι | f x - α = 0} ∨
      SeparatesSet (fun x ↦ f x - α) {x : ι | g x - β = 0}) :
    ¬ Convex ℝ (Set.range fun x : ι ↦ ![f x, g x]) :=
  h.elim not_convex_jointQuadRange_of_separatesSet not_convex_jointQuadRange_of_separatesSet_symm

/-- **Rotated separation lemma for non-convex joint numerical ranges**: if
`Set.range fun x ↦ ![f x, g x]` is not convex, then there exist a missing point
`![α, β] ∉ Set.range fun x ↦ ![f x, g x]` and a nonzero direction `(d₁, d₂)`
(`d₁ ^ 2 + d₂ ^ 2 ≠ 0`) such that `d₁ * (f x - α) + d₂ * (g x - β)` separates the line
preimage `{x | -d₂ * (f x - α) + d₁ * (g x - β) = 0}`. -/
theorem exists_rotated_separatesSet_of_not_convex_jointQuadRange {f g : ι → ℝ}
    (hnot : ¬ Convex ℝ (Set.range fun x : ι ↦ ![f x, g x])) :
    ∃ α β d₁ d₂ : ℝ,
      ![α, β] ∉ Set.range (fun x : ι ↦ ![f x, g x]) ∧
      d₁ ^ 2 + d₂ ^ 2 ≠ 0 ∧
      SeparatesSet (fun x ↦ d₁ * (f x - α) + d₂ * (g x - β))
        {x : ι | -d₂ * (f x - α) + d₁ * (g x - β) = 0} := by
  unfold Convex StarConvex at hnot
  push Not at hnot
  obtain ⟨p, ⟨u, rfl⟩, q, ⟨v, rfl⟩, a, b, ha, hb, hab, hnot_mem⟩ := hnot
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne ha fun ha0 ↦ hnot_mem ?_
    subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    exact ⟨v, by simp⟩
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne hb fun hb0 ↦ hnot_mem ?_
    subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    exact ⟨u, by simp⟩
  let α : ℝ := a * f u + b * f v
  let β : ℝ := a * g u + b * g v
  have hz_eq : a • ![f u, g u] + b • ![f v, g v] = ![α, β] := by
    ext i
    fin_cases i <;> rfl
  have hαβ_not_mem : ![α, β] ∉ Set.range (fun x : ι ↦ ![f x, g x]) := hz_eq ▸ hnot_mem
  have ha_eq : a = 1 - b := by linarith
  have hb_eq : b = 1 - a := by linarith
  let d₁ : ℝ := f v - f u
  let d₂ : ℝ := g v - g u
  have hd_pos : 0 < d₁ ^ 2 + d₂ ^ 2 := by
    by_contra! hle
    have hd₁ : d₁ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    have hd₂ : d₂ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    have hfv : f v = f u := sub_eq_zero.mp hd₁
    have hgv : g v = g u := sub_eq_zero.mp hd₂
    have hα : α = f u := by dsimp [α]; rw [hfv, hb_eq]; ring
    have hβ : β = g u := by dsimp [β]; rw [hgv, hb_eq]; ring
    exact hαβ_not_mem (hα ▸ hβ ▸ ⟨u, rfl⟩)
  refine ⟨α, β, d₁, d₂, hαβ_not_mem, hd_pos.ne', separatesSet_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine Set.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    change -d₂ * (f w - α) + d₁ * (g w - β) = 0 at hw1
    change d₁ * (f w - α) + d₂ * (g w - β) = 0 at hw2
    have hfw0 : (d₁ ^ 2 + d₂ ^ 2) * (f w - α) = 0 := by
      calc (d₁ ^ 2 + d₂ ^ 2) * (f w - α)
          = -d₂ * (-d₂ * (f w - α) + d₁ * (g w - β)) +
              d₁ * (d₁ * (f w - α) + d₂ * (g w - β)) := by ring
        _ = 0 := by rw [hw1, hw2]; ring
    have hgw0 : (d₁ ^ 2 + d₂ ^ 2) * (g w - β) = 0 := by
      calc (d₁ ^ 2 + d₂ ^ 2) * (g w - β)
          = d₁ * (-d₂ * (f w - α) + d₁ * (g w - β)) +
              d₂ * (d₁ * (f w - α) + d₂ * (g w - β)) := by ring
        _ = 0 := by rw [hw1, hw2]; ring
    have hfw : f w = α := sub_eq_zero.mp ((mul_eq_zero.mp hfw0).resolve_left hd_pos.ne')
    have hgw : g w = β := sub_eq_zero.mp ((mul_eq_zero.mp hgw0).resolve_left hd_pos.ne')
    exact hαβ_not_mem (mem_range_pair_iff_coords.mpr ⟨w, hfw, hgw⟩)
  · have hfu_sub : f u - α = -b * d₁ := by dsimp [α, d₁]; rw [ha_eq]; ring
    have hgu_sub : g u - β = -b * d₂ := by dsimp [β, d₂]; rw [ha_eq]; ring
    refine ⟨u, ?_, ?_⟩
    · change -d₂ * (f u - α) + d₁ * (g u - β) = 0
      rw [hfu_sub, hgu_sub]
      ring
    · rw [hfu_sub, hgu_sub]
      have hval : d₁ * (-b * d₁) + d₂ * (-b * d₂) = -(b * (d₁ ^ 2 + d₂ ^ 2)) := by ring
      rw [hval]
      exact neg_lt_zero.mpr (mul_pos hb_pos hd_pos)
  · have hfv_sub : f v - α = a * d₁ := by dsimp [α, d₁]; rw [hb_eq]; ring
    have hgv_sub : g v - β = a * d₂ := by dsimp [β, d₂]; rw [hb_eq]; ring
    refine ⟨v, ?_, ?_⟩
    · change -d₂ * (f v - α) + d₁ * (g v - β) = 0
      rw [hfv_sub, hgv_sub]
      ring
    · rw [hfv_sub, hgv_sub]
      have hval : d₁ * (a * d₁) + d₂ * (a * d₂) = a * (d₁ ^ 2 + d₂ ^ 2) := by ring
      rw [hval]
      exact mul_pos ha_pos hd_pos

/-- Exact rotated level-set separation characterization of planar non-convexity of
`Set.range fun x ↦ ![f x, g x]`. -/
theorem not_convex_jointQuadRange_iff_exists_rotated_separatesSet {f g : ι → ℝ} :
    ¬ Convex ℝ (Set.range fun x : ι ↦ ![f x, g x]) ↔
      ∃ α β d₁ d₂ : ℝ,
        d₁ ^ 2 + d₂ ^ 2 ≠ 0 ∧
        SeparatesSet (fun x ↦ d₁ * (f x - α) + d₂ * (g x - β))
          {x : ι | -d₂ * (f x - α) + d₁ * (g x - β) = 0} := by
  refine ⟨fun hnot ↦ ?_, fun ⟨α, β, d₁, d₂, _, hsep⟩ hconv ↦ ?_⟩
  · obtain ⟨α, β, d₁, d₂, _, hd, hsep⟩ :=
      exists_rotated_separatesSet_of_not_convex_jointQuadRange hnot
    exact ⟨α, β, d₁, d₂, hd, hsep⟩
  · let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -d₂
        | 0, 1 => d₁
        | 1, 0 => d₁
        | 1, 1 => d₂
    let f' : ι → ℝ := fun x ↦ -d₂ * f x + d₁ * g x + 0
    let g' : ι → ℝ := fun x ↦ d₁ * f x + d₂ * g x + 0
    let α' : ℝ := -d₂ * α + d₁ * β
    let β' : ℝ := d₁ * α + d₂ * β
    have hlin : (⇑(Matrix.toLin' R)) = fun z ↦ R *ᵥ z + 0 := by
      ext z i
      simp [Matrix.toLin'_apply]
    have himg : (Matrix.toLin' R) '' Set.range (fun x ↦ ![f x, g x]) =
        Set.range (fun x ↦ ![f' x, g' x]) := by
      rw [hlin, image_mulVec_add_range_pair]
      rfl
    have hconv' : Convex ℝ (Set.range fun x : ι ↦ ![f' x, g' x]) :=
      himg ▸ hconv.linear_image (Matrix.toLin' R)
    have hsep' : SeparatesSet (fun x ↦ g' x - β') {x : ι | f' x - α' = 0} := by
      have hset :
          {x : ι | f' x - α' = 0} = {x : ι | -d₂ * (f x - α) + d₁ * (g x - β) = 0} := by
        ext x
        dsimp [f', α']
        constructor <;> intro hx <;> linarith
      have hfun :
          (fun x : ι ↦ g' x - β') = fun x : ι ↦ d₁ * (f x - α) + d₂ * (g x - β) := by
        ext x
        dsimp [g', β']
        ring
      rwa [hset, hfun]
    exact not_convex_jointQuadRange_of_separatesSet hsep' hconv'

end JointQuadRange

/-! ### Concrete `Fin 2` Separation and Equality $\mathcal{S}$-Lemma Witnesses -/

section Witnesses

/-- Concrete `Fin 2` positive separation witness: for `f(x) = -x₀² + x₁² + 1` and `g(x) = 2 x₀`,
`g` satisfies `Matrix.HasTwoSideSlater`, separates both `{x | f x = 0}` and `{x | f x < 0}`,
certifies failure of the global equality $\mathcal{S}$-lemma multiplier despite
`∀ x, g x = 0 → 0 ≤ f x`, and renders `Set.range fun x ↦ ![f x, g x]` non-convex. -/
theorem exists_separatesSet_and_sLemma_equality_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (a₀ b₀ : ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      HasTwoSideSlater (inhomogQuad B b b₀) ∧
      SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0} ∧
      SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x < 0} ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x) ∧
      (¬ ∃ lam : ℝ, ∀ x : Fin 2 → ℝ,
        0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x) ∧
      ¬ Convex ℝ
        (Set.range fun x : Fin 2 → ℝ ↦ ![inhomogQuad A a a₀ x, inhomogQuad B b b₀ x]) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := ![1, 0]
  let a₀ : ℝ := 1
  let b₀ : ℝ := 0
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := isSymm_zero
  have hEvalA : ∀ x : Fin 2 → ℝ, inhomogQuad A a a₀ x = -x 0 ^ 2 + x 1 ^ 2 + 1 := fun x ↦ by
    simp only [inhomogQuad_apply, A, a, a₀, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hEvalB : ∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = 2 * x 0 := fun x ↦ by
    simp only [inhomogQuad_apply, B, b, b₀, zero_mulVec, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hSepZero :
      SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0} := by
    refine separatesSet_iff.mpr ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, ?_, ?_⟩
    · change inhomogQuad A a a₀ x = 0 at hxA
      change inhomogQuad B b b₀ x = 0 at hxB
      rw [hEvalA] at hxA
      rw [hEvalB] at hxB
      have hx0 : x 0 = 0 := by linarith
      rw [hx0] at hxA
      nlinarith [sq_nonneg (x 1)]
    · refine ⟨![-1, 0], ?_, ?_⟩
      · change inhomogQuad A a a₀ ![-1, 0] = 0
        rw [hEvalA]
        norm_num
      · rw [hEvalB]
        norm_num
    · refine ⟨![1, 0], ?_, ?_⟩
      · change inhomogQuad A a a₀ ![1, 0] = 0
        rw [hEvalA]
        norm_num
      · rw [hEvalB]
        norm_num
  have hSlater : HasTwoSideSlater (inhomogQuad B b b₀) := hSepZero.hasTwoSideSlater
  have hSepLt :
      SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x < 0} := by
    refine separatesSet_iff.mpr ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, ?_, ?_⟩
    · change inhomogQuad A a a₀ x < 0 at hxA
      change inhomogQuad B b b₀ x = 0 at hxB
      rw [hEvalA] at hxA
      rw [hEvalB] at hxB
      have hx0 : x 0 = 0 := by linarith
      rw [hx0] at hxA
      nlinarith [sq_nonneg (x 1)]
    · refine ⟨![-2, 0], ?_, ?_⟩
      · change inhomogQuad A a a₀ ![-2, 0] < 0
        rw [hEvalA]
        norm_num
      · rw [hEvalB]
        norm_num
    · refine ⟨![2, 0], ?_, ?_⟩
      · change inhomogQuad A a a₀ ![2, 0] < 0
        rw [hEvalA]
        norm_num
      · rw [hEvalB]
        norm_num
  obtain ⟨hE1, hnotE2⟩ := (sLemma_equality_sep_iff hA hB hSlater).mpr hSepLt
  have hnotConv :
      ¬ Convex ℝ (Set.range fun x : Fin 2 → ℝ ↦ ![inhomogQuad A a a₀ x, inhomogQuad B b b₀ x]) := by
    apply not_convex_jointQuadRange_of_separatesSet (α := 0) (β := 0)
    simpa only [sub_zero] using hSepZero
  exact ⟨A, B, a, b, a₀, b₀, hA, hB, hSlater, hSepZero, hSepLt, hE1, hnotE2, hnotConv⟩

/-- Concrete `Fin 2` negative separation witness: for the unit circle `f(x) = x₀² + x₁² - 1` and
the exterior line `g(x) = 2 x₀ - 4`, `g` satisfies `Matrix.HasTwoSideSlater` and `{x | f x = 0}` is
nonempty and disjoint from `{x | g x = 0}`, yet `{x | g x = 0}` separates neither `{x | f x = 0}`
nor `{x | f x < 0}`, and the equality $\mathcal{S}$-lemma holds with a global multiplier `lam`. -/
theorem exists_not_separatesSet_disjoint_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (a₀ b₀ : ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      HasTwoSideSlater (inhomogQuad B b b₀) ∧
      {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0}.Nonempty ∧
      Disjoint {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0}
        {x : Fin 2 → ℝ | inhomogQuad B b b₀ x = 0} ∧
      ¬ SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0} ∧
      ¬ SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x < 0} ∧
      ∃ lam : ℝ, ∀ x : Fin 2 → ℝ,
        0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := ![1, 0]
  let a₀ : ℝ := -1
  let b₀ : ℝ := -4
  have hA : A.IsSymm := isSymm_one
  have hB : B.IsSymm := isSymm_zero
  have hEvalA : ∀ x : Fin 2 → ℝ, inhomogQuad A a a₀ x = x 0 ^ 2 + x 1 ^ 2 - 1 := fun x ↦ by
    simp only [inhomogQuad_apply, A, a, a₀, one_mulVec, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply]
    ring
  have hEvalB : ∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = 2 * x 0 - 4 := fun x ↦ by
    simp only [inhomogQuad_apply, B, b, b₀, zero_mulVec, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hSlater : HasTwoSideSlater (inhomogQuad B b b₀) :=
    ⟨⟨![0, 0], by rw [hEvalB]; norm_num⟩, ⟨![3, 0], by rw [hEvalB]; norm_num⟩⟩
  have hNonempty : {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0}.Nonempty :=
    ⟨![1, 0], by change inhomogQuad A a a₀ ![1, 0] = 0; rw [hEvalA]; norm_num⟩
  have hDisj :
      Disjoint {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0}
        {x : Fin 2 → ℝ | inhomogQuad B b b₀ x = 0} := by
    refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
    change inhomogQuad A a a₀ x = 0 at hxA
    change inhomogQuad B b b₀ x = 0 at hxB
    rw [hEvalA] at hxA
    rw [hEvalB] at hxB
    have hx0 : x 0 = 2 := by linarith
    rw [hx0] at hxA
    nlinarith [sq_nonneg (x 1)]
  have hnotSepZero :
      ¬ SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x = 0} := by
    intro hsep
    obtain ⟨_, _, ⟨v, hvA, hvB⟩⟩ := separatesSet_iff.mp hsep
    change inhomogQuad A a a₀ v = 0 at hvA
    rw [hEvalA] at hvA
    rw [hEvalB] at hvB
    nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1)]
  have hnotSepLt :
      ¬ SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x < 0} := by
    intro hsep
    obtain ⟨_, _, ⟨v, hvA, hvB⟩⟩ := separatesSet_iff.mp hsep
    change inhomogQuad A a a₀ v < 0 at hvA
    rw [hEvalA] at hvA
    rw [hEvalB] at hvB
    nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1)]
  have hE1 : ∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x :=
    fun x hxB ↦ by
      rw [hEvalB] at hxB
      rw [hEvalA]
      have hx0 : x 0 = 2 := by linarith
      rw [hx0]
      nlinarith [sq_nonneg (x 1)]
  have hLam := (sLemma_equality_iff_of_not_separatesSet hA hB hSlater hnotSepLt).mp hE1
  exact ⟨A, B, a, b, a₀, b₀, hA, hB, hSlater, hNonempty, hDisj, hnotSepZero, hnotSepLt, hLam⟩

/-- Sharpness of `Matrix.HasTwoSideSlater` in `Matrix.sLemma_equality_sep_iff` on `Fin 2`: for
`f(x) = 2 x₀ x₁` and `g(x) = x₀² ≥ 0`, `HasTwoSideSlater g` fails, `∀ x, g x = 0 → 0 ≤ f x` holds,
no `lam : ℝ` satisfies `0 ≤ f x + lam * g x` for all `x`, yet `{x | g x = 0}` does not separate
`{x | f x < 0}`. -/
theorem exists_sLemma_equality_slater_sharpness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (a₀ b₀ : ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      ¬ HasTwoSideSlater (inhomogQuad B b b₀) ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = 0 → 0 ≤ inhomogQuad A a a₀ x) ∧
      (¬ ∃ lam : ℝ, ∀ x : Fin 2 → ℝ,
        0 ≤ inhomogQuad A a a₀ x + lam * inhomogQuad B b b₀ x) ∧
      ¬ SeparatesSet (inhomogQuad B b b₀) {x : Fin 2 → ℝ | inhomogQuad A a a₀ x < 0} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let a : Fin 2 → ℝ := 0
  let b : Fin 2 → ℝ := 0
  let a₀ : ℝ := 0
  let b₀ : ℝ := 0
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsSymm := isSymm_diagonal _
  have hEvalA : ∀ x : Fin 2 → ℝ, inhomogQuad A a a₀ x = 2 * x 0 * x 1 := fun x ↦ by
    simp only [inhomogQuad_apply, A, a, a₀, mulVec, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
    ring
  have hEvalB : ∀ x : Fin 2 → ℝ, inhomogQuad B b b₀ x = x 0 ^ 2 := fun x ↦ by
    simp only [inhomogQuad_apply, B, b, b₀, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hnotSlater : ¬ HasTwoSideSlater (inhomogQuad B b b₀) := by
    rintro ⟨⟨y, hy⟩, _⟩
    rw [hEvalB] at hy
    nlinarith [sq_nonneg (y 0)]
  refine ⟨A, B, a, b, a₀, b₀, hA, hB, hnotSlater, ?_, ?_, fun hsep ↦
    hnotSlater hsep.hasTwoSideSlater⟩
  · intro x hxB
    rw [hEvalB] at hxB
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
    rw [hEvalA, hx0]
    norm_num
  · rintro ⟨lam, hlam⟩
    have htest := hlam ![1, -(|lam| + 1)]
    rw [hEvalA, hEvalB] at htest
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, one_pow, mul_one] at htest
    linarith [le_abs_self lam, abs_nonneg lam]

end Witnesses

end Matrix
